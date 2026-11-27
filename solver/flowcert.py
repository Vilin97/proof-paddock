"""Untrusted exact solver and flow-certificate generator for Proof Paddock.

Nothing here is trusted. The Lean checker re-verifies every path, capacity,
bound and branch. This module only searches for a certificate that Lean will
accept.

Bound used at every branch node (M = forced walls, F = forced open):
for any lambda = num/den >= 0 and any family of weighted horse/positive-cell ->
boundary/bee paths that avoid water and M and respect the capacities

    source edge of positive cell c : den * points(c)
    sink edge of bee c             : den * 4
    interior visit of grass c notin F: num

every admissible placement W with M <= W, W cap F = {} satisfies

    den * score(W) <= den * (P - points(M)) + num * (budget - |M|) - total_flow.
"""
from __future__ import annotations

import collections
import dataclasses
from fractions import Fraction
from typing import Optional

import networkx as nx
from networkx.algorithms.flow import preflow_push, edmonds_karp

INF = float("inf")

GRASS, WATER, HORSE, CHERRY, APPLE, BEE = "grass", "water", "horse", "cherry", "apple", "bee"


def tile_of(c: str):
    if c in "~#":
        return WATER
    if c == "H":
        return HORSE
    if c == "C":
        return CHERRY
    if c == "G":
        return APPLE
    if c == "S":
        return BEE
    if c.isdigit():
        return ("portal", int(c))
    if "a" <= c <= "z":
        return ("portal", 10 + ord(c) - ord("a"))
    return GRASS


POINTS = {WATER: 0, CHERRY: 4, APPLE: 11, BEE: -4}


def points(t) -> int:
    return POINTS.get(t, 1) if not isinstance(t, tuple) else 1


@dataclasses.dataclass
class Board:
    rows: list[str]
    budget: int

    def __post_init__(self):
        self.w = len(self.rows[0])
        self.h = len(self.rows)
        self.n = self.w * self.h
        self.tiles = [tile_of(ch) for r in self.rows for ch in r]
        self.horse = self.tiles.index(HORSE)
        self.grass = [i for i in range(self.n) if self.tiles[i] == GRASS]
        self.portal_groups = collections.defaultdict(list)
        for i, t in enumerate(self.tiles):
            if isinstance(t, tuple):
                self.portal_groups[t[1]].append(i)
        self.nbrs = [self._nbrs(i) for i in range(self.n)]
        self.P = sum(points(t) for t in self.tiles if points(t) > 0)

    def on_edge(self, i):
        x, y = i % self.w, i // self.w
        return x == 0 or y == 0 or x == self.w - 1 or y == self.h - 1

    def _nbrs(self, i):
        if self.tiles[i] == WATER:
            return []
        x, y = i % self.w, i // self.w
        out = []
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            a, b = x + dx, y + dy
            if 0 <= a < self.w and 0 <= b < self.h:
                j = b * self.w + a
                if self.tiles[j] != WATER:
                    out.append(j)
        t = self.tiles[i]
        if isinstance(t, tuple):
            out += [j for j in self.portal_groups[t[1]] if j != i and j not in out]
        return out

    def reach(self, walls) -> list[int]:
        walls = set(walls)
        if self.horse in walls:
            return []
        seen = {self.horse}
        stack = [self.horse]
        while stack:
            i = stack.pop()
            for j in self.nbrs[i]:
                if j not in seen and j not in walls:
                    seen.add(j)
                    stack.append(j)
        return sorted(seen)

    def evaluate(self, walls) -> Optional[int]:
        """Score of an enclosure, or None if the horse escapes / walls illegal."""
        walls = set(walls)
        if len(walls) > self.budget or any(self.tiles[i] != GRASS for i in walls):
            return None
        r = self.reach(walls)
        if any(self.on_edge(i) for i in r):
            return None
        return sum(points(self.tiles[i]) for i in r)


# ---------------------------------------------------------------- flow network

def build_network(b: Board, M: frozenset, F: frozenset, num: int, den: int):
    """Node-split network. ('i', c) -> ('o', c) carries interior visits.
    Only cells still reachable from the horse past the forced walls get source edges."""
    G = nx.DiGraph()
    live = set(b.reach(M))
    for c in range(b.n):
        t = b.tiles[c]
        if t == WATER or c in M:
            continue
        cap = num if (t == GRASS and c not in F) else None
        if cap is None:
            G.add_edge(("i", c), ("o", c))  # infinite
        else:
            G.add_edge(("i", c), ("o", c), capacity=cap)
        for d in b.nbrs[c]:
            if d not in M:
                G.add_edge(("o", c), ("i", d))  # infinite
        if c == b.horse:
            G.add_edge("s", ("o", c))
        elif points(t) > 0 and c in live:
            G.add_edge("s", ("o", c), capacity=den * points(t))
        if t == BEE:
            G.add_edge(("o", c), "t", capacity=den * 4)
        if b.on_edge(c):
            G.add_edge(("o", c), "t")
            G[("o", c)]["t"].pop("capacity", None)
    return G


@dataclasses.dataclass
class Leaf:
    num: int
    den: int
    paths: list  # list of (amount, [cells])
    flow: int


def max_flow_paths(b: Board, M, F, num, den, want_paths=True):
    G = build_network(b, M, F, num, den)
    if "s" not in G or "t" not in G:
        side = set(nx.descendants(G, "s")) | {"s"} if "s" in G else {"s"}
        return 0, [], side, False
    # Infinite-capacity s-t path => unbounded flow (horse escapes regardless).
    try:
        R = preflow_push(G, "s", "t")
    except nx.NetworkXUnbounded:
        return None, None, None, True
    flow_value = R.graph["flow_value"]
    # Source side of min cut in residual network.
    seen = {"s"}
    stack = ["s"]
    while stack:
        u = stack.pop()
        for v, attr in R[u].items():
            if v not in seen and attr["capacity"] - attr["flow"] > 0:
                seen.add(v)
                stack.append(v)
    paths = decompose(R) if want_paths else []
    return flow_value, paths, seen, False


def decompose(R):
    """Decompose a flow into s-t paths (cycles discarded)."""
    flow = collections.defaultdict(dict)
    for u in R:
        for v, attr in R[u].items():
            if attr["flow"] > 0:
                flow[u][v] = attr["flow"]
    paths = []
    while flow["s"]:
        path = ["s"]
        pos = {"s": 0}
        u = "s"
        while u != "t":
            v = next(iter(flow[u]))
            if v in pos:  # cycle: cancel it
                cyc = path[pos[v]:] + [v]
                amt = min(flow[a][c] for a, c in zip(cyc, cyc[1:]))
                for a, c in zip(cyc, cyc[1:]):
                    flow[a][c] -= amt
                    if flow[a][c] == 0:
                        del flow[a][c]
                for x in path[pos[v] + 1:]:
                    del pos[x]
                path = path[: pos[v] + 1]
                u = v
                continue
            pos[v] = len(path)
            path.append(v)
            u = v
        amt = min(flow[a][c] for a, c in zip(path, path[1:]))
        for a, c in zip(path, path[1:]):
            flow[a][c] -= amt
            if flow[a][c] == 0:
                del flow[a][c]
        cells = [node[1] for node in path[1:-1] if node[0] == "o"]
        paths.append((int(amt), cells))
    return paths


def bound_at(b: Board, M, F, lam: Fraction):
    num, den = lam.numerator, lam.denominator
    fv, _, side, unbounded = max_flow_paths(b, M, F, num, den, want_paths=False)
    kk = b.budget - len(M)
    PM = live_value(b, M)
    if unbounded:
        return -INF, 0, side
    g = Fraction(den * PM + num * kk - int(fv), den)
    walls = cut_walls(b, side)
    return g, len(walls), side


def live_value(b: Board, M) -> int:
    return sum(max(points(b.tiles[c]), 0) for c in b.reach(M))


def cut_walls(b: Board, side):
    if side is None:
        return []
    return sorted(c for c in b.grass if ("i", c) in side and ("o", c) not in side)


def best_lambda(b: Board, M, F, lam_max=Fraction(64)):
    """Minimise the convex piecewise-linear bound g(lambda) over lambda >= 0."""
    kk = b.budget - len(M)
    if kk < 0:
        return None
    cache = {}

    def ev(l):
        if l not in cache:
            cache[l] = bound_at(b, M, F, l)
        return cache[l]

    lo, hi = Fraction(0), lam_max
    glo, mlo, _ = ev(lo)
    if glo == -INF:
        return lo, glo
    if mlo <= kk:
        return lo, glo
    ghi, mhi, _ = ev(hi)
    best = min((glo, lo), (ghi, hi))
    # lines: g = a + slope*lambda, slope = kk - m
    for _ in range(40):
        slo, shi = kk - mlo, kk - mhi
        if shi <= 0 or slo >= 0 or slo == shi:
            break
        alo = glo - slo * lo
        ahi = ghi - shi * hi
        x = (ahi - alo) / (slo - shi)
        if x <= lo or x >= hi:
            break
        # Keep denominators small so Lean numbers stay small.
        x = x.limit_denominator(64)
        if x <= lo or x >= hi:
            break
        gx, mx, _ = ev(x)
        best = min(best, (gx, x))
        line_val = alo + slo * x
        if gx <= line_val:
            break
        if kk - mx < 0:
            lo, glo, mlo = x, gx, mx
        elif kk - mx > 0:
            hi, ghi, mhi = x, gx, mx
        else:
            break
    return best[1], best[0]


# ---------------------------------------------------------------- branch & bound

@dataclasses.dataclass
class Node:
    kind: str  # "leaf" | "split" | "over"
    pivot: int = -1
    leaf: Optional[Leaf] = None
    wall: Optional["Node"] = None
    open: Optional["Node"] = None


class Solver:
    def __init__(self, b: Board, node_limit=5000):
        self.b = b
        self.best = None
        self.best_walls = None
        self.nodes = 0
        self.node_limit = node_limit

    def consider(self, walls):
        s = self.b.evaluate(walls)
        if s is not None and (self.best is None or s > self.best):
            self.best, self.best_walls = s, sorted(walls)

    def solve(self):
        self._search(frozenset(), frozenset())
        return self.best, self.best_walls

    def _search(self, M, F):
        self.nodes += 1
        if self.nodes > self.node_limit:
            raise TimeoutError
        b = self.b
        if len(M) > b.budget:
            return
        lam, g = best_lambda(b, M, F)
        _, _, side = bound_at(b, M, F, lam)
        walls = cut_walls(b, side) if side else []
        self.consider(set(walls) | set(M))
        self.consider(set(M))
        if self.best is not None and g < self.best + 1:
            return
        if g == -INF:
            return
        pivot = self.choose(M, F, walls, side)
        if pivot is None:
            return
        self._search(M | {pivot}, F)
        self._search(M, F | {pivot})

    def choose(self, M, F, walls, side):
        live = set(self.b.reach(M))
        free = [c for c in walls if c not in M and c not in F and c in live]
        if free:
            return free[0]
        # fall back: any grass adjacent to the relaxed region
        b = self.b
        for c in b.grass:
            if c in live and c not in M and c not in F and side and ("o", c) not in side:
                if any(("o", d) in side for d in b.nbrs[c]):
                    return c
        for c in b.grass:
            if c in live and c not in M and c not in F:
                return c
        return None


def certify(b: Board, target: int, node_limit=2000):
    """Build a certificate tree proving every admissible score <= target."""
    count = [0]

    def go(M, F):
        count[0] += 1
        if count[0] > node_limit:
            raise TimeoutError
        if len(M) > b.budget:
            return Node("over")
        lam, g = best_lambda(b, M, F)
        if g < target + 1:
            num, den = lam.numerator, lam.denominator
            fv, paths, side, unbounded = max_flow_paths(b, M, F, num, den)
            if unbounded:
                # Unbounded: find an infinite path and give it a huge amount.
                path = infinite_path(b, M, F)
                kk = b.budget - len(M)
                PM = live_value(b, M)
                amt = den * PM + num * kk - den * (target + 1) + 1
                return Node("leaf", leaf=Leaf(num, den, [(max(amt, 1), path)], max(amt, 1)))
            return Node("leaf", leaf=Leaf(num, den, paths, int(fv)))
        _, _, side = bound_at(b, M, F, lam)
        walls = cut_walls(b, side)
        pivot = Solver(b).choose(M, F, walls, side) if True else None
        if pivot is None:
            raise RuntimeError("cannot branch")
        return Node("split", pivot=pivot, wall=go(M | {pivot}, F), open=go(M, F | {pivot}))

    tree = go(frozenset(), frozenset())
    return tree, count[0]


def infinite_path(b: Board, M, F):
    """Horse -> boundary path through cells that can never be walls."""
    ok = lambda c: b.tiles[c] != WATER and c not in M and (b.tiles[c] != GRASS or c in F)
    prev = {b.horse: None}
    q = collections.deque([b.horse])
    while q:
        u = q.popleft()
        if b.on_edge(u):
            path = []
            while u is not None:
                path.append(u)
                u = prev[u]
            return path[::-1]
        for v in b.nbrs[u]:
            if v not in prev and ok(v):
                prev[v] = u
                q.append(v)
    raise RuntimeError("no infinite path")


def tree_stats(t: Node):
    if t.kind == "split":
        a, b_ = tree_stats(t.wall), tree_stats(t.open)
        return tuple(x + y for x, y in zip(a, b_))
    if t.kind == "leaf":
        return (1, len(t.leaf.paths), sum(len(p) for _, p in t.leaf.paths))
    return (1, 0, 0)


# ---------------------------------------------------------------- Lean output

def lean_cert(t: Node) -> str:
    if t.kind == "over":
        return ".over"
    if t.kind == "leaf":
        L = t.leaf
        routes = ", ".join(
            f"⟨{amt}, {cells[0]}, [{', '.join(map(str, cells[1:]))}], {cells[-1]}⟩" for amt, cells in L.paths
        )
        return f".leaf ⟨{L.num}, {L.den}, [{routes}]⟩"
    return f"(.split {t.pivot} ({lean_cert(t.wall)}) ({lean_cert(t.open)}))"


def lean_board(b: Board) -> str:
    rows = ",\n   ".join(f'"{r}"' for r in b.rows)
    return f"Board.ofRows\n  [{rows}] {b.budget}"


def lean_file(b: Board, walls, score: int, tree: Node, header: str = "") -> str:
    return f"""{header}
open EncloseHorse EncloseHorse.Flow

/-- The puzzle. `~` water, `.` grass, `H` horse, `C` cherry, `G` apple, `S` bee, digits portals. -/
def puzzle : Board := {lean_board(b)}

/-- The proposed optimal walls, as cell indices (row * width + column). -/
def solution : Placement := [{', '.join(map(str, sorted(walls)))}]

/-- Untrusted certificate data: a branch tree of weighted escape routes. -/
def certificate : Cert :=
  {lean_cert(tree)}

/-- The solution is legal, encloses the horse, scores {score}, and nothing scores more. -/
theorem solution_optimal : Optimal puzzle solution :=
  optimal_of_certify (T := {score}) (cert := certificate) (by decide +kernel)

theorem solution_score : score puzzle solution = {score} := by decide +kernel

#print axioms solution_optimal
"""

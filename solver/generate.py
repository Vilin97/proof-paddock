"""Deterministic daily puzzle generator.

    python3 solver/generate.py 2026-11-26 --out site/levels --lean lean/Daily

For each date: seed a RNG from the date, propose random boards, solve each one
exactly with the (untrusted) flow branch-and-bound, and keep the first board that

  * is a real puzzle (the horse starts free, the best fence uses most of the budget,
    and the best enclosure is a meaningful part of the map), and
  * has a small optimality certificate, so Lean checks it in seconds.

Outputs a JSON file for the website and a Lean file whose theorem
`solution_optimal : Optimal puzzle solution` the kernel checks.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import random
import sys
import time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from flowcert import (  # noqa: E402
    Board, Solver, certify, tree_stats, lean_file, lean_cert, Node, GRASS, WATER, points,
)

GENERATOR_VERSION = 1
MAX_LEAVES = 6
MAX_ROUTE_CELLS = 900


def rng_for(date: str, attempt: int) -> random.Random:
    h = hashlib.sha256(f"proof-paddock/v{GENERATOR_VERSION}/{date}/{attempt}".encode()).hexdigest()
    return random.Random(int(h, 16))


def make_board(rng: random.Random) -> tuple[list[str], int] | None:
    w, h = rng.randint(11, 14), rng.randint(11, 14)
    grid = [["." for _ in range(w)] for _ in range(h)]

    # Lakes: overlapping blobs grown by random walks.
    n_lakes = rng.randint(5, 10)
    for _ in range(n_lakes):
        x, y = rng.randrange(w), rng.randrange(h)
        for _ in range(rng.randint(6, 26)):
            grid[y][x] = "~"
            dx, dy = rng.choice(((1, 0), (-1, 0), (0, 1), (0, -1)))
            x, y = min(max(x + dx, 0), w - 1), min(max(y + dy, 0), h - 1)
    # Rivers: a couple of long thin channels make chokepoints.
    for _ in range(rng.randint(1, 3)):
        if rng.random() < 0.5:
            y = rng.randrange(h)
            for x in range(w):
                if rng.random() < 0.85:
                    grid[y][x] = "~"
                if rng.random() < 0.3:
                    y = min(max(y + rng.choice((-1, 1)), 0), h - 1)
        else:
            x = rng.randrange(w)
            for y in range(h):
                if rng.random() < 0.85:
                    grid[y][x] = "~"
                if rng.random() < 0.3:
                    x = min(max(x + rng.choice((-1, 1)), 0), w - 1)

    interior = [(x, y) for y in range(1, h - 1) for x in range(1, w - 1) if grid[y][x] == "."]
    if not interior:
        return None
    hx, hy = rng.choice(interior)
    grid[hy][hx] = "H"

    # Keep only the horse's component; everything else becomes water.
    seen = {(hx, hy)}
    stack = [(hx, hy)]
    while stack:
        x, y = stack.pop()
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            a, b = x + dx, y + dy
            if 0 <= a < w and 0 <= b < h and (a, b) not in seen and grid[b][a] != "~":
                seen.add((a, b))
                stack.append((a, b))
    for y in range(h):
        for x in range(w):
            if (x, y) not in seen:
                grid[y][x] = "~"
    # Crop to the land's bounding box: the board's edge is where the horse escapes.
    xs = [x for x, _ in seen]
    ys = [y for _, y in seen]
    x0, x1, y0, y1 = min(xs), max(xs), min(ys), max(ys)
    grid = [row[x0:x1 + 1] for row in grid[y0:y1 + 1]]
    seen = {(x - x0, y - y0) for x, y in seen}
    hx, hy = hx - x0, hy - y0
    w, h = x1 - x0 + 1, y1 - y0 + 1
    if w < 9 or h < 9 or hx in (0, w - 1) or hy in (0, h - 1):
        return None
    land = [(x, y) for (x, y) in seen if (x, y) != (hx, hy)]
    if len(land) < 0.4 * w * h:
        return None

    def place(sym, count):
        spots = [p for p in land if grid[p[1]][p[0]] == "."]
        rng.shuffle(spots)
        for x, y in spots[:count]:
            grid[y][x] = sym

    place("C", rng.randint(1, 4))  # cherries
    if rng.random() < 0.55:
        place("G", 1)  # golden apple
    place("S", rng.choice((0, 0, 1, 2, 3)))  # bees
    if rng.random() < 0.2:
        place("0", 2)  # one portal pair

    budget = rng.randint(5, 10)
    return ["".join(r) for r in grid], budget


def interesting(b: Board, best: int, walls: list[int]) -> bool:
    if b.evaluate([]) is not None:  # already enclosed
        return False
    if len(walls) < max(b.budget - 1, 4):
        return False
    region = b.reach(walls)
    land = sum(1 for t in b.tiles if t != WATER)
    if len(region) < 0.18 * land or len(region) < 15:
        return False
    # The best fence should beat the best fence using two fewer walls by a margin.
    small = Board(b.rows, b.budget - 2)
    try:
        s2, _ = Solver(small, node_limit=400).solve()
    except TimeoutError:
        return True
    return s2 is None or best - s2 >= 6


def generate(date: str, max_attempts: int = 400, verbose: bool = False):
    for attempt in range(max_attempts):
        rng = rng_for(date, attempt)
        made = make_board(rng)
        if made is None:
            continue
        rows, budget = made
        b = Board(rows, budget)
        try:
            best, walls = Solver(b, node_limit=300).solve()
        except TimeoutError:
            continue
        if best is None or not interesting(b, best, walls):
            continue
        try:
            tree, _ = certify(b, best, node_limit=60)
        except (TimeoutError, RuntimeError):
            continue
        leaves, nroutes, ncells = tree_stats(tree)
        if leaves > MAX_LEAVES or ncells > MAX_ROUTE_CELLS:
            continue
        if verbose:
            print(f"{date}: attempt {attempt} {b.w}x{b.h} k={budget} best={best} "
                  f"leaves={leaves} routes={nroutes} cells={ncells}", file=sys.stderr)
        return b, best, walls, tree, attempt
    raise RuntimeError(f"no puzzle found for {date}")


def tree_json(t: Node):
    if t.kind == "over":
        return {"kind": "over"}
    if t.kind == "leaf":
        return {"kind": "leaf", "num": t.leaf.num, "den": t.leaf.den,
                "routes": [{"amount": a, "cells": c} for a, c in t.leaf.paths]}
    return {"kind": "split", "pivot": t.pivot, "wall": tree_json(t.wall), "open": tree_json(t.open)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("dates", nargs="+")
    ap.add_argument("--out", default="site/levels")
    ap.add_argument("--lean", default="lean/Daily")
    args = ap.parse_args()
    out = pathlib.Path(args.out)
    lean_dir = pathlib.Path(args.lean)
    out.mkdir(parents=True, exist_ok=True)
    lean_dir.mkdir(parents=True, exist_ok=True)
    for date in args.dates:
        t0 = time.time()
        b, best, walls, tree, attempt = generate(date, verbose=True)
        mod = "D" + date.replace("-", "_")
        header = f"import Paddock.FlowCert\n\n/-! Proof Paddock daily puzzle for {date}. -/\nnamespace Daily.{mod}"
        lean = lean_file(b, walls, best, tree, header) + f"\nend Daily.{mod}\n"
        (lean_dir / f"{mod}.lean").write_text(lean)
        leaves, nroutes, ncells = tree_stats(tree)
        data = {
            "date": date,
            "generator": GENERATOR_VERSION,
            "attempt": attempt,
            "width": b.w,
            "height": b.h,
            "budget": b.budget,
            "rows": b.rows,
            "optimum": best,
            "solution": walls,
            "region": b.reach(walls),
            "positiveTotal": sum(max(points(b.tiles[c]), 0) for c in b.reach([])),
            "certificate": tree_json(tree),
            "stats": {"leaves": leaves, "routes": nroutes, "routeCells": ncells},
            "leanModule": f"Daily.{mod}",
        }
        (out / f"{date}.json").write_text(json.dumps(data, separators=(",", ":")))
        print(f"{date}: {b.w}x{b.h} k={b.budget} optimum={best} leaves={leaves} "
              f"routes={nroutes} ({time.time() - t0:.1f}s)")


if __name__ == "__main__":
    main()

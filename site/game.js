// Game rules, mirroring the Lean definitions in EncloseHorseVerified/Game.lean.
// `~`/`#` water, `.` grass, `H` horse, `C` cherry, `G` golden apple, `S` bee,
// `0-9`/`a-z` portals (matching labels are linked).

export const POINTS = { grass: 1, horse: 1, cherry: 4, apple: 11, bee: -4, portal: 1, water: 0 };

export function tileOf(ch) {
  if (ch === "~" || ch === "#") return { kind: "water" };
  if (ch === "H") return { kind: "horse" };
  if (ch === "C") return { kind: "cherry" };
  if (ch === "G") return { kind: "apple" };
  if (ch === "S") return { kind: "bee" };
  if (/[0-9]/.test(ch)) return { kind: "portal", label: ch.charCodeAt(0) - 48 };
  if (/[a-z]/.test(ch)) return { kind: "portal", label: 10 + ch.charCodeAt(0) - 97 };
  return { kind: "grass" };
}

export class Board {
  constructor(rows, budget) {
    this.rows = rows;
    this.budget = budget;
    this.w = rows[0].length;
    this.h = rows.length;
    this.n = this.w * this.h;
    this.tiles = rows.join("").split("").map(tileOf);
    this.horse = this.tiles.findIndex((t) => t.kind === "horse");
    const portals = new Map();
    this.tiles.forEach((t, i) => {
      if (t.kind === "portal") {
        if (!portals.has(t.label)) portals.set(t.label, []);
        portals.get(t.label).push(i);
      }
    });
    this.nbrs = this.tiles.map((t, i) => {
      if (t.kind === "water") return [];
      const x = i % this.w, y = Math.floor(i / this.w), out = [];
      for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) {
        const a = x + dx, b = y + dy;
        if (a >= 0 && a < this.w && b >= 0 && b < this.h) {
          const j = b * this.w + a;
          if (this.tiles[j].kind !== "water") out.push(j);
        }
      }
      if (t.kind === "portal") {
        for (const j of portals.get(t.label)) if (j !== i && !out.includes(j)) out.push(j);
      }
      return out;
    });
  }
  points(i) { return POINTS[this.tiles[i].kind]; }
  isGrass(i) { return this.tiles[i].kind === "grass"; }
  onEdge(i) {
    const x = i % this.w, y = Math.floor(i / this.w);
    return x === 0 || y === 0 || x === this.w - 1 || y === this.h - 1;
  }
  /** Cells reachable by the horse (a Set). */
  reach(walls) {
    const seen = new Set([this.horse]);
    const stack = [this.horse];
    while (stack.length) {
      const i = stack.pop();
      for (const j of this.nbrs[i]) {
        if (!seen.has(j) && !walls.has(j)) { seen.add(j); stack.push(j); }
      }
    }
    return seen;
  }
  /** { enclosed, region, score, escape } for a Set of walls. */
  evaluate(walls) {
    const region = this.reach(walls);
    let enclosed = true;
    for (const i of region) if (this.onEdge(i)) { enclosed = false; break; }
    let score = 0;
    if (enclosed) for (const i of region) score += this.points(i);
    return { enclosed, region, score, escape: enclosed ? null : this.escapePath(walls) };
  }
  /** A shortest path from the horse to the board edge, if the horse can escape. */
  escapePath(walls) {
    const prev = new Map([[this.horse, -1]]);
    const queue = [this.horse];
    for (let q = 0; q < queue.length; q++) {
      const i = queue[q];
      if (this.onEdge(i)) {
        const path = [];
        for (let k = i; k !== -1; k = prev.get(k)) path.push(k);
        return path.reverse();
      }
      for (const j of this.nbrs[i]) {
        if (!prev.has(j) && !walls.has(j)) { prev.set(j, i); queue.push(j); }
      }
    }
    return null;
  }
}

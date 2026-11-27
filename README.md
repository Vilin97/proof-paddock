# Proof Paddock

**A daily fencing puzzle where every best answer comes with a machine-checked proof.**

Play: **https://vilin97.github.io/proof-paddock/**

> Proof Paddock is an **unofficial, fan-made recreation built for fun**, inspired by
> [enclose.horse](https://enclose.horse/). It is not affiliated with or endorsed by its creators.
> Go play the original! The artwork and puzzles here are original.

Build walls on grass to fence the horse away from the board's edge. Your score is the area of
its paddock (+1 per cell, cherries +4, golden apples +11, bees −4). When you submit, you see the
best possible score and a [Lean 4](https://lean-lang.org) proof that nothing beats it.
The proof is checked by Lean's kernel and opens in [lean4web](https://live.lean-lang.org).

## What is proved

For each daily puzzle, `lean/Daily/D<date>.lean` proves

```lean
theorem solution_optimal : Optimal puzzle solution
```

`Optimal`, `admissible`, `score` and the reachability semantics are the specification from
[EncloseHorseVerified](https://github.com/Vilin97/EncloseHorseVerified), copied unchanged into
`lean/EncloseHorseVerified/`. `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.
There is no `sorry` and no `native_decide`.

## Escape-route certificates

The search for the best fence is untrusted Python (`solver/`). It also emits a **flow certificate**
that Lean checks in a few seconds with `decide +kernel`.

Fix a price λ = num/den ≥ 0. A route carries some amount from the horse or a positive cell along
legal horse moves (orthogonal steps and portals, never water). Lean checks these capacities:

| Resource | Capacity |
|---|---|
| routes starting at cell c ≠ horse | den · max(points c, 0), and 0 if c is unreachable |
| routes ending at a non-edge cell c | den · max(−points c, 0), so only bees absorb flow |
| routes passing through buildable grass | num |

For any admissible fence W with region S, each route is cut somewhere. Either it starts outside S
(that value is forfeited), or it ends at a bee inside S (the penalty is paid), or it steps from S
into a wall. Summing these gives

```
den · score(W) ≤ den · P + num · (budget − |forced walls|) − total flow
```

`Paddock/FlowCert.lean` proves this (`leaf_sound`). A small branch tree splits on single cells
(wall or open) when one bound is not tight. The tree is proved sound (`tree_sound`), and
`optimal_of_certify` turns an accepted certificate into `Optimal`.
The best λ comes from a parametric min-cut, and the routes from a max-flow decomposition.
On the generated puzzles, a single leaf, with no branching, is almost always tight.

## Daily pipeline

`.github/workflows/daily.yml` runs every day, and on every push to `main`. It:

1. generates any missing puzzles from yesterday through a week ahead (`scripts/ensure_days.py`,
   `solver/generate.py`). A date seeds the generator, and a board is kept only if it is a real
   puzzle and its certificate is small;
2. compiles every new proof in the pinned Lake project, and again as a self-contained single file
   on lean4web's Lean version (`scripts/verify.py`);
3. commits the puzzles and verification records, then deploys `site/` to GitHub Pages.

## Layout

| Path | What |
|---|---|
| `site/` | Static website: `game.js` (rules), `app.js` (UI), `sprites.js` (original SVG art) |
| `site/levels/` | One JSON per day: board, optimum, solution, certificate, verification record |
| `lean/Paddock/FlowCert.lean` | Certificate checker and its soundness proof |
| `lean/EncloseHorseVerified/` | Game rules and specification (from EncloseHorseVerified) |
| `lean/Daily/` | One generated proof per day |
| `solver/` | Untrusted exact solver, certificate search, puzzle generator |
| `scripts/` | Bundling, verification and daily automation |
| `tests/rules_parity.py` | Checks that the website's JS rules agree with the reference |

## Local development

```sh
cd lean && lake build && cd ..
pip install -r solver/requirements.txt
python3 solver/generate.py 2026-12-24        # writes site/levels and lean/Daily
python3 scripts/build_site.py                # bundles site/proofs
python3 scripts/verify.py                    # kernel-checks new proofs
python3 -m http.server -d site 8000
```

## License

MIT. The Lean game specification is from EncloseHorseVerified (MIT, same author).
The game concept belongs to the creators of enclose.horse.

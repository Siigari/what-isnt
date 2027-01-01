# What Isn't: the files behind the paper

"What Isn't: absolutely maximally entangled states of four parties, one of them a qubit", David Pietz, version 2, December 31, 2026: https://davidpietz.com/what-isnt
What is new in version 2: Theorem 3 (c) is complete for b >= 12 (Steps 3, 4 and 5 of its proof, in Section 6 and Appendix D). Every number of a theorem is as it was. Version 1 is in `version-1`.
Not peer reviewed. I asked the questions; the programs were written by AI systems. Lucy and Claude are two instances of Claude (Anthropic) that worked separately, Mara is ChatGPT (OpenAI). No human expert has checked any of this. If you find a mistake, please write to me: math@davidpietz.com

## Run everything

    python run_all.py 4

One line for each check, about 40 minutes with 4 processes. The number is how many run at the same time. `python run_all.py 4 diagonals` runs only the lines with that word. All output goes to `results.txt`; the one in this archive is from my computer. You need Python 3.9 or newer with numpy, scipy, sympy, numba and, for Proposition 22, python-flint (used here: Python 3.9.2, numpy 2.0.2, scipy 1.13.1, sympy 1.14.0, numba 0.60.0, python-flint 0.6.0). Nothing outside this folder is read or written.

The best use of these files is to try to break them: change a size, a starting point or a bound, and see whether the checks notice.

## What proves what

Lean: checked by the proof assistant Lean 4. Exact: integers, fractions or algebraic numbers. Balls: every number comes with a guaranteed error bound (the library Arb). Bounded: double precision with a bound for every rounding error. Measured: numbers only, no proof.

| in the paper | program | arithmetic |
|---|---|---|
| Theorem 1 and the complete list for a small C (Theorem 9) | `lean/`, start with `lean/README.md` | Lean |
| Section 3, what the linear program sees | `two-qubits/lp_test.py` | exact |
| Section 3, why 2235 is a hole | `two-qubits/shadow_test.py` | measured (the proof is in the text) |
| Proposition 10, only one way | proof by Mara in `mara/When-four-is-forced.md`; `mara/check_forced_four.py`, `mara/lucy_four_test.py` | measured (the proof is in the text) |
| Theorem 1, 2235, a second proof (three copies) | `knots/proof_2235.py`, `knots/check_rules.py` | exact |
| Section 3, how far away | `all/holes_formula.py` | measured |
| Section 3, the bounds are reached, the cubes for every phase, what D says about the state | `knots/reached.py` | measured |
| Section 3, how far away 2235 is, seen from below | `knots/copies_2235.py 5 12` (ten minutes, 6 GB); 2, 3 and 4 copies take seconds | measured |
| Proposition 13, 2235 stays 3/10 away, exactly | `second-claude/draft-10/swap_proof.py` (4 s, plain Python), `five_copies.py`; Lucy's recount of the dimension 199 and of the matrices: `recount_2235.py .` | exact |
| Theorem 3 (a), the 371 small sizes | `all/check_base.py`, `all/glue.py` | exact |
| Theorem 3 (a), the small codes | `all/seedrun.py b,c,d`, `all/seed459.py`, `knots/exact_cert.py`, `knots/exact_rest.py` | exact |
| Theorem 3 (b), the chain | `all/chain.py arith 45 100`, `all/chain.py states 6` | exact, measured |
| Theorem 3 (b), b = 10 ... 14: the 72 kinds of pieces | `all/small_chain.py` | exact |
| Section 6, the vectors for any weights | `second-claude/frames.py 3000`, and `vectors` in `all/thin.py` | measured (the proof is in the text) |
| Section 6, the 5 x 6 table | `all/sliding.py table` | exact, measured |
| Theorem 3 (c), first part: diagonals | `all/diagonals.py weights B C`, `all/diagonals.py states N seed` | exact, measured |
| Theorem 3 (c), second part, Steps 1 and 2 | `all/thin.py` (by Lucy, from the text), `second-claude/strip.py` (by Claude). Both also contain Step 3 as it was in version 1, and so does `second-claude/design.py` | exact, measured (the proof is in the text) |
| Theorem 3 (c), all five steps, size by size: none of the 1,603,821 sizes stays open | `edge/all_sizes.py 12 40 100` (by Lucy, from the text) | exact |
| Theorem 3 (c), Step 3 | `edge/edge2.py step3 12 24 200`; the four special sizes: `edge/cut.py list`; states: `edge/build2.py step3 12 13 4` | exact, measured (the proof is in the text, except for the four sizes) |
| Appendix D, Step 4 | `edge/edge2.py last 12 120`; the 104 sizes that are cut one by one: `edge/cut.py list`; the 18 tables: `edge/tables.py`; states: `edge/build2.py`, `edge/aligned_state.py 16 6 3` | exact, measured |
| Appendix D, Step 5 | `edge/count.py sizes 12 40 3`, `edge/count.py any 12 40 200`, `edge/count.py chains 26`; states: `edge/state.py chain 12 14 13, any 12 14 2`; mistakes on purpose: `edge/wrong.py` | exact, measured (the proof is in the text) |
| Steps 3, 4 and 5 by their author | `second-claude/the-edge/`, `second-claude/the-sliver/`, each with its own note and programs | exact, measured |
| Section 1, for b >= 12 only the groups B, C, AD matter | `edge/cover.py 12 14 250` | exact |
| Section 6, sliding intervals, another way to the edge | proof in `other-ways/sliding-intervals.pdf`, program `all/sliding.py` | exact, measured |
| Section 6, Mara's blocks, a third way to the edge | proof in `mara/Grid-36.md`, program `mara/grid_36.py`, states from it `all/blocks.py` | exact, measured |
| Section 6, 2 x 9 x 11 x 48 and other small grids | `all/rooks.py b c E` | found by a search, then exact and measured |
| how far diagonals alone reach | `all/diag_reach.py` | a search, no proof |
| Theorem 3 (d), 2 x 3 x 6 x 9 and the tilings | `all/edge.py` | exact |
| Theorem 3 (e), the walk | `all/domino.py` | measured (the proof is in the text) |
| Theorem 3 (e), three rows | `all/three_rows.py`, `all/three_block.py`, `all/three_base.py`, `all/spin_cert.py` | exact, bounded |
| Theorem 3 (f), the formula | `knots/family.py` | measured (the proof is in the text) |
| Section 4, Mara's 16 entries and the formula in one line are the same state | `knots/sixteen.py` | exact, measured |
| Theorem 3 (g), two qubits, m up to 40 | `all/two_qubits.py`, `all/two_spins.py`, `all/ladder.py`; by hand: `all/gap.py states` | bounded, exact, measured |
| Proposition 21, two and three copies | `two-qubits/proof_check.py`, `two-qubits/edges.py`, `two-qubits/build.py 3 4 5` | exact, measured |
| Proposition 22, all m >= 5000 | `last-row/whole.py 1 8 14` (odd m) and `last-row/whole.py 0 8 14` (even m), with `rig.py`, `eqs.py`, `cf.py`, `ball.py`; `last-row/uniq.py` | balls |
| Proposition 22, m = 41 to 5001 | `last-row/single.py 8 41 5001` and `last-row/double.py 41 5001`, two programs with different formulas; the numbers are in `last-row/numbers.npz` | balls, bounded |
| Proposition 22, attempts to break it | `last-row/sample.py 1 5 5`, `last-row/state5.py 5001` | measured |
| Proposition 22, a second proof by the other Claude, in C++ | `second-claude/last-row/large.cpp` (all m >= 5000), `single.cpp` (m = 41 to 5001), report in `check-last-row.md`; `cpp.py` builds and runs them | directed rounding |
| Theorem 3 (h), the 286 systems up to 12 | `all/box12.py`, `all/corner.py`, table in `all/box12.txt` | exact |
| Theorem 4, the window | `window/window.py`, `window/window_top.py` | measured (the proof is in the text) |
| Theorem 5 (i) | `lean/WhatIsnt/Quarter.lean` | Lean |
| Theorem 5 for 2 x 3 x 5 and 2 x 4 x 7, from the lists that Klyachko printed in 2004 | `window/klyachko.py FILE`, where FILE is the PDF of his paper (https://arxiv.org/pdf/quant-ph/0409113). It isn't in this archive, so `run_all.py` leaves this line out | exact |
| Theorem 5, no smallest gap | `all/gap.py states`, `all/gap.py search 0` to `3`; by its author: `mara/` | measured (the proof is in the text) |
| Section 11, the 352 systems | `all/holes.py`, list in `all/holes-352.txt` | measured |
| Appendix A, the explicit states | `knots/exact_2334_2336.py`, `knots/exact_forms.py` | exact |
| everything printed in the paper | `all/readpaper.py` reads the numbers from `what-isnt.tex` | exact, measured |

`run_all.py` does the square of Proposition 22 completely, but only the sizes 41 to 700 and every 40th size after that. For all 4961 sizes run the two commands in the table; they take about two hours of processor time each. `last-row/single-41-5001.csv` is what the first one found here.

`all/seeds` holds the starting points and the logs of the small codes, and the designs for three rows. The other programs in `all` made them (`three_design.py`, `three_anneal.py`, `three_fill.py`, `seedall.py`); they are searches and prove nothing.

## A second opinion

`mara` holds five notes of ChatGPT (Mara) with their programs, as I got them: its own proof of Theorem 5 (ii) and (iii); the general version, with a first part of k levels instead of a qubit and other ways to measure; a short proof of Theorem 5 (i) with the case in which three parts have to share; the construction with 2 x 2 blocks near the edge (`Grid-36.md`); and the proof that 2234 and 2244 have only one AME state (`When-four-is-forced.md`). Lucy checked all five; `all/three_sides.py` is her own way to the numbers of the third. The notes here and in `second-claude` keep the numbers of the drafts they were written for, so a Proposition 20 or 21 there is Proposition 21 or 22 here, and a Lemma 17 or 18 is Lemma 18 or 19.

`lean` holds the Lean project of the other Claude. Lucy built it again on my computer, ran the second checker `leanchecker` over it and read the pages with the definitions line by line.

`second-claude` holds the programs of the other Claude. It wrote them itself and used none of the ones above for its proofs; for the small codes it used the same starting points.

- `whole_numbers.py` proves the small pieces of the three rows, the 4 x 4 cases and 2 x 2 x m x (2m-1) for m = 5 to 40 with whole numbers only, with its own equations and starting points.
- `second_look.py` checks the walk and the three rows once more, in fractions.
- `certify.py` proves 2 x 2 x 6 x 9, 6 x 10 and 9 x 15 in ball arithmetic (it needs the package python-flint, so `run_all.py` leaves it out).
- `atoms.py` and `inserts.pdf`: another proof of Theorem 3 (c) for b >= 60 and 2d <= (b-7)c, and proofs for Section 10.
- `family_exact.py` checks the formula of Section 4. `notes.md` are its notes from the afternoon, with its own proof of the window. `checked.txt` is the log of its checks of the paper.
- `the-edge` and `the-sliver` are its two notes with Steps 3, 4 and 5 of Theorem 3 (c), as I got them, each with its programs. Lucy's reports on them are `edge/edge-check.md` and `edge/sliver-check.md`; her programs in `edge` were written from the text of the notes alone.
- `thin-strip.pdf` is its proof for Lemma 18 and for the second part of Theorem 3 (c) in version 1, as I got it, and `frames.py`, `design.py`, `strip.py` are the programs for it. `checks.py` holds its checks of the first part of (c), of the two qubits by hand and of Theorem 5, written from the text of the paper. `checked-5.txt` is what they printed there.

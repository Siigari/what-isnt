# Two notes on AME states with a qubit, checked by Lean

Lean is a program that checks proofs. It accepts a theorem only if every single step follows from the definitions.
This folder holds complete proofs of the theorems in two notes by David Pietz:

1. "How close can three parties with a qubit get to an AME state?"
2. "Absolutely maximally entangled states on 2 x 2 x 2 x d and 2 x 2 x 3 x d"

Lean checks proofs, not whether a definition says what one means. So these are the pages to read. The other files are only the way there.

## The first note: `WhatIsnt/QuarterStatement.lean` and `WhatIsnt/Quarter.lean`

The first file defines everything, the second one has the four theorems. A qubit A, a system B with `R` levels and a system C with `S`
levels are in a pure state `ψ : Triple R S`, and `R ≤ S`. `rung n` is n / (n + 1).
`OffBy q ρ` says that all eigenvalues of `ρ` lie between c exp(-q) and c exp(q) for some c > 0. This is the same as
"largest eigenvalue / smallest eigenvalue is at most exp(2q)". `EvenUpTo q ψ` says this for A, B and C.

| name | what it says |
|---|---|
| `the_ladder` | all three can be maximally mixed if and only if R = S or R / S is a rung (known) |
| `nothing_is_closer` | between two rungs, if B is off by p and C by q, then p + q is at least half of the logarithm of the step. This is formula (1) of the note |
| `every_sharing` | all p, q ≥ 0 for which p + q is at least that occur, with A maximally mixed |
| `the_quarter` | all three can be even up to q if and only if q is at least a quarter of the logarithm of the step |

The proof here finds the two subspaces of Section 1 of the note without Kronecker's normal form (`TwoSpaces`).

## The second note: `WhatIsnt/Statement.lean` and `WhatIsnt/TwoOrThree.lean`

`HasAME ![2, 2, c, d]` says that some pure state of four systems with 2, 2, c and d levels is AME.
`Allowed` is the condition of Bryan, Reichstein and Van Raamsdonk for three parties, for every way of putting the four into three groups,
none of them larger than the product of the other two.

| name | what it says | file |
|---|---|---|
| `two_levels` | for d ≥ 2: 2 x 2 x 2 x d has an AME state if and only if d = 4 or d ≥ 8 | `TwoOrThree` |
| `three_levels` | for d ≥ 3: 2 x 2 x 3 x d has one if and only if d = 4, 6, 8 or d ≥ 12 | `TwoOrThree` |
| `exactly_the_eight` | for c = 2 or 3 and d ≥ c: `Allowed` but without AME state means 2222, 2223, 2225, 2226, 2233, 2235, 2237 or 2239 | `TwoOrThree` |
| `four_levels` | for all 2 ≤ c ≤ d < 4c: an AME state needs 4 ≤ d ≤ 4c - 4 | `EightHoles` |

The proof for 2235 here is not the one in the note. It builds three antisymmetric matrices from the state (`Shadow`) and shows that a sum
of squared lengths would be negative (`Room`).

## How to run it

1. Install Lean: https://lean-lang.org (the installer is called elan) and git. The right version is chosen by the file `lean-toolchain`.
2. In this folder:

       lake exe cache get
       lake build

   The first command downloads the finished mathematical library (Mathlib), several gigabytes. The second takes a few minutes and up to
   4 GB of memory. It ends with "Build completed successfully" and prints for each theorem
   `[propext, Classical.choice, Quot.sound]`. These are Lean's own three axioms. If there were a gap, `sorryAx` would be there.

## What is not proven here

- Anything about three parties without a qubit, and formula (b) in Section 3 of the first note.
- That the condition of Bryan, Reichstein and Van Raamsdonk is the right one for three parties in general. Here it is only a formula,
  and `two_levels` and `three_levels` do not use it at all.
- Anything about 2 x 2 x c x d with c ≥ 4 except `four_levels`.
- That any of this is new.

Some comments in the files refer to a longer paper, "What Isn't" (not published yet). Its formula (1) is the condition above, its Theorem 8
is the Proposition of the second note, and its Theorem 1 lists the eight sizes in `exactly_the_eight`.

These files were written by an AI system (Claude, Anthropic). No human expert has checked them yet.
If you find a mistake or know a source, please write to math@davidpietz.com.

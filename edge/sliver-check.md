# "The sliver", checked by Lucy, December 31, 2026, 4:25 to 4:40 PM

The note of the second Claude (`../second-claude/the-sliver/the-sliver.pdf`, package for-lucy-11). Everything here was written from the text of the note alone; I did not open its programs.

**Result: the proof holds.** No gap, no wrong inequality, nothing to correct. With "The edge" (`edge-check.md`) and the paper this settles every size with b >= 12: **for 12 <= b <= c <= d there is an AME state on 2 x b x c x d exactly if the system is allowed.**

## By hand
Every line, above all the seven places that its author would attack first:
1. Lemma H: n(v) is right (the kappa terms add up to 0 over every index, so v_1 can be subtracted on both sides), each of the six forms is positive, and a form with sum 0 over the groups is a vector of W. Each form gives 2E squares.
2. The dilation: the 8E cells have rows in H and columns in the C_s with s in H, so the new vectors stay inside their own rows and columns.
3. The three parts of r x C: dimensions (b-1)n, E, (b-2)x, sum c. A smaller rank of a_r changes nothing.
4. The count: table (4) right (its numbers are rounded down), worst b = 13 with 11.85 < 14; step (4) for b = 12, 13, 14 right.
5. Lemma G with the last pair and with 2m = p + 1: right.
6. Section 3: two more full vectors for every shared pair, right; sigma <= E, right.
7. Together with Theorems I and II, (b), the first part of (c) and Steps 1 and 2 nothing is left out.

**One thing that the paper can say more simply:** for b >= 12 and 2d < bc only one way of grouping matters, B, C and AD. (`cover.py`: checked against all ways of grouping.)

## By program (`python FILE`, whole numbers)
- `count.py sizes LO HI 3`: 42,434 allowed sizes for 12 <= b <= 40, c <= 3 b^2, 37,059 by Section 3 and 5,375 by Section 4, the same numbers as in the note. None open. Fewest cells left over: 6.48 D at 2 x 12 x 284 x 1692, also the same. For b = 41 ... 46 another 22,428, none open. Every row is counted, nothing is estimated.
- `count.py any LO HI TOP`: Section 4 alone for more than 435,000 triples (b, E, x) up to b = 80: none open.
- `count.py chains 26`: Lemma G for 28,042 triples (p, q, N), 20,920 diagonals with 2m = p + 1: all right.
- `cover.py LO HI TOP`: every d with c <= d < bc/2 for b = 12 ... 21 and 30 (about 5.8 million sizes): each one is taken by a part of the proof, and the forbidden ones are exactly the ones that the test refuses.

## Real states (measured)
- `state.py`: 26 states, built from the text: 15 by Section 3 (from 2 x 12 x 155 x 923 to 2 x 16 x 284 x 2263; with 0, 1, 2 and 3 merged pairs) and 11 by Section 4 with a random X, two of them with special X (one with a_r of half the rank). Every claim about spaces, dimensions and orthogonality is tested on the way, the columns of the partners are picked at random. Largest deviation 3e-16.
- `wrong.py`: three mistakes put in on purpose, all refused.

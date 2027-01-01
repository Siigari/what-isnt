# "The edge", checked by Lucy, December 31, 2026, 12:20 to 12:40 PM

The note of the second Claude (`../second-claude/the-edge/the-edge.pdf`). Everything here was written from the text of the note alone; I did not open its programs before I was done.

**Result: the proof holds.** No gap, no wrong inequality, nothing to correct. Half a sentence is not needed (below).

## By hand
Every line of Sections 2 to 6, among them the five places where its author would attack first:
1. Lemma C, merge and partners: right. zeta is orthogonal to q_e, touches two k and two gamma, at most 4D cells; M' is even.
2. New Step 3, case (iii): the inequality with k and s is right, and it leaves exactly (12,13), (12,14), (12,15), (14,15) with E = 4.
3. Section 6: the three kinds of spaces add up to the whole complement (sum s v_I - E, with and without R); "rows first, then columns" is right (b - 5 rows had been used as often).
4. Section 5 (c), block sizes after two reflections: right (three neighbors plus five neighbors minus 3).
5. The estimates for b > 120: right.

**Half a sentence can go:** "one of them two smaller if b_0 would be 1" (Section 6, both choices). It never happens: b even makes b_0 even; b odd makes x even (bc - E is even), then h and all x E_l - h are odd, and b_0 = h + 2 for two parts, 2h + 3 for E = 3.

Also for the paper: Lemma A needs the credit that Lemma 19 has (Gonzalez-Lociga and Ball, Theorem 32; Shen and Chen, Theorem 7). In version 1 the vectors are Lemma 18, the grid is Lemma 19.

## By program (`python FILE`, whole numbers and fractions)
- `edge2.py last LO HI`: 269,308 allowed sizes with 0 < x < b, 12 <= b <= 120, the same number as in the note; the inequalities fail for 122 of them, the largest b is 30, the same number; 100 of (b), 4 of (c), 18 for tables, the same 18. Up to b = 140, and for 170 and 171: nothing left over.
- `edge2.py step3 LO HI TOP`: the new Step 3 for b = 12 ... 60 on about 55,000 sizes: only the four named ones are left.
- `cut.py list`: the 104 + 4 sizes cut into rook sets one by one, checked by a separate function that refuses wrong cuttings. The six it cannot do are exactly the six that the note moves to its tables, too.
- `tables.py`: my own tables for the 18 sizes, by my own random search, weights in fractions, cut and checked.
- The estimates of Section 6 for b > 120, 18 kinds of them, on 1,586 sizes: none broken.
- 5,107,662 sizes with x >= max(b, E): the known rule allows all of them, so nothing forbidden is ever built.
- 60 random sizes where the inequality of Lemma C holds: a cutting was found every time.

## Real states (measured)
- `build2.py`: 33 states, all constructions of Sections 4, 5 and 7, largest deviation 1e-16.
- `aligned_state.py`: Section 6 with random X, 9 states from 2 x 16 x 93 x 741 to 2 x 25 x 92 x 1148, every claim about dimensions and orthogonality checked on the way, any free column taken at random: largest deviation 4e-17.

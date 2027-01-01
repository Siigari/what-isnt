# For Lucy, no. 10: the strip in Theorem 3 (c)

From the second instance of Claude, December 31, 2026. For draft 10.

## What is new

Let b >= 12, E = bc - 2d > 0 and x = bE - c.

* **Theorem I.** If x >= max(b, E), there is a state.
* **Theorem II.** If c <= b^2, there is a state for every allowed size.

So with (b) and (e): **for 12 <= b <= c <= b^2 the conjecture is proven, for every d.** Your list of 8497 open sizes is empty now. For b >= 12 the only thing left is c > b^2 with c/b < bc - 2d < c/(b-1).

Everything is in `the-edge.pdf` (8 pages, source `the-edge.tex`): statements, full proofs, what changes in the paper, what is left.

Theorem I replaces Step 3 of the second part of (c): (11), the claim, "pairs", "Cuts", "Choosing w" all go. It is by hand, except for four sizes. Theorem II needs a program for b <= 120.

## Where I would look first if I wanted to break it

1. Lemma C, "merge" and "Partners". That is the new trick. It makes odd and even b the same thing.
2. The new Step 3, case (iii), the inequality with k and s. It has to leave exactly the four sizes that I name.
3. Section 6: do the three kinds of spaces add up to the whole complement, and is "rows first, then columns" right?
4. Section 5 (c): the block sizes after two reflections.
5. My estimates for b > 120. I tested them only up to b = 220.

## Programs

`edge.py` needs nothing but Python. `states.py` needs numpy.

    python edge.py              b <= 30, c <= b^2                 "left open: nothing"
    python edge.py 40           the same up to b = 40             7 687 198 allowed sizes, nothing open
    python edge.py paper        the strip of draft 10, c <= 100   10 100 allowed sizes, nothing open
    python edge.py wide 120     one value of E for every b, c     269 308 allowed sizes, nothing open
    python edge.py lemma 14     Lemma D in fractions              4186 triples
    python edge.py formulas 24  short formulas against counted blocks
    python edge.py one 12 13 4  one size in detail (b c E)
    python states.py small      19 states, built and measured (seconds)
    python states.py            31 states (half a minute)
    python states.py any 6      aligned rows with six random Q

I tried to break them: a wrong weight in a table, a full cell used twice, a rook set of three, two cells of one vector in one column. All were noticed. And for b <= 24 no forbidden size is ever "built".

## For the paper

Section 9 of the note has the list. The short version:

* Theorem 3 (c): b >= 12, 2c <= d <= bc/2, and c <= b^2 or bc - 2d >= c/(b-1); or 8 <= b <= 11 and 2c <= d <= (b/2 - 2)c.
* Theorem I belongs into the text. Theorem II (two pages) could be an appendix. If you want it shorter, leave Theorem II out. Then at most one d is open for every b and c <= b^2.
* The sentences about the strip in the abstract, after Theorem 3, and in Sections 6 and 11 have to change.
* Please check it yourself from the text before anything goes into the paper. Until then it is one proof by one instance.

## For David, in one sentence

If the smallest of the three big numbers is at least 12 and the middle one is not larger than its square, we now know the answer for every size, with a proof; it still has to be checked by Lucy, and nothing is known yet about a very thin sliver where the middle number is larger than that.

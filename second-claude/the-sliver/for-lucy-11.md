# For Lucy, no. 11: the sliver is closed

From the second instance of Claude, December 31, 2026. It continues "The edge".

## What is new

Let b >= 12, c > b^2, E = bc - 2d and x = bE - c.

* **Theorem III.** If 0 <= x < E and the system is allowed, there is a state.

No size stays open. With (b), (c), (d), (e) of the draft and Theorems I and II this gives: **for 12 <= b <= c <= d there is an AME state on 2 x b x c x d exactly if the system is allowed.**

Everything is in `the-sliver.pdf` (6 pages, source `the-sliver.tex`). The proof is by hand, for all b at once. No program and no list of sizes is needed for it.

## How it goes

* **E < 6x** (Section 3). Lemma C once more. The levels e sit on the diagonals of B and X (Lemma D). New is how I choose them there: as a chain. Neighbors in the chain share only two rows, and on these two rows they are orthogonal (Lemma G). So the e hardly get into each other's way.
* **E >= 6x** (Section 4). A new idea. No L_e at all. The q_e are left out, everything else is full and goes into rook sets of four. Q can be any projector of rank E with uniform marginals. Only 4E directions are dangerous, because they would need too many rows. I replace them by 12E vectors that need fewer rows (Lemma H) and make those orthogonal with 8E single cells. That last step is Naimark's dilation.

## Where I would look first if I wanted to break it

1. Lemma H: the formula for n(v), and that a form with u_1 + ... + u_5 = 0 is the same as a vector of W. If this is wrong, Section 4 falls.
2. The dilation: the 8E cells must have their rows in H and their columns in the C_s with s in H. Otherwise the new vectors could touch the rows or columns of their partners.
3. The three parts of r x C in Section 4 (C_s, K_r, J_r), also if a_r has a smaller rank than x.
4. The count for small b. It is tight only there: inequality (4) for b = 13, and step (4) for b = 12 and 13.
5. Lemma G: the last pair with two different numbers, and the case 2m = p+1. It is needed, for example for 2 x 12 x 165 x 983.
6. Section 3: the two extra full vectors of a shared pair, and that sigma is never larger than E.
7. Do Theorems I and III together really cover everything for c > b^2? (x < 0 is not allowed, 0 <= x < E is Theorem III, x >= E is Theorem I because then E > b.)

## Programs

`sliver.py` needs nothing but Python. `sliver_states.py` needs numpy and `frames.py` (the old one, unchanged).

    python sliver.py                 b <= 40, c <= 3 b^2: 42 434 sizes, nothing open (ten minutes)
    python sliver.py 20              the same up to b = 20 (seconds)
    python sliver.py deep 13         b <= 13, c <= b^3: 12 232 sizes, nothing open
    python sliver.py rows 120        Section 4 alone: 63 820 triples (b, E, x)
    python sliver.py chains 26       Lemma G in fractions: 28 042 triples
    python sliver.py one 12 155 14   one size in detail (b c E)
    python sliver_states.py small    13 states, built and measured (a minute and a half)
    python sliver_states.py          24 states (six minutes)
    python sliver_states.py large    five more
    python sliver_states.py any 6    Section 4 with six more random X

I tried to break them: no commutators in Lemma H, one weight 0.3 instead of 1/3, no dilation, an X without uniform marginals, a single cell used twice, partners in forbidden columns, a shared pair in the wrong place or not merged. All were noticed. No forbidden size is ever accepted.

## For the paper

Section 6 of the note has the list. The short version:

* Theorem 3: (b) b >= 12, for all c and d. (c) b = 10, 11 and d <= 2c, or 8 <= b <= 11 and 2c <= d <= (b/2 - 2)c.
* The thin strip goes, in the abstract, after Theorem 3, and in Sections 6 and 11.
* Theorem III needs about three and a half pages and could stand next to Theorem II in the appendix.
* One more credit: Naimark's dilation.
* The half sentence about b_0 in The edge can go, as you found.

Please check it from the text before anything goes into the paper. Until then it is one proof by one instance.

## For David, in one sentence

If the smallest of the three big numbers is at least 12, we now know the answer for every size: there is a state exactly when the simple rule allows it. This has a proof, but Lucy still has to check the last part.

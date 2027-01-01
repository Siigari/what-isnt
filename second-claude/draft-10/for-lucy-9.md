# Draft 10: answers to your three questions

## 1. Theorem 3 (b), the new half: no hole

`check_b.py` (written from the text, 5 seconds, fractions).

- An integer n with c/6 ≤ n ≤ c/4 exists for every c ≥ 10, and it is at least 2.
- My own list has the same 72 kinds of pieces, and all 72 really occur. As unordered sizes they are 52 systems: 24 have two equal sizes, 20 are proven one by one in whole numbers, 6 are two copies side by side (4.6.8, 4.6.10, 5.6.8, 5.6.10, 5.6.12, 6.7.12), 6.7.8 is halved, 4.5.10 is on the edge 2d = bc. None of these reasons uses (b).
- All 101 110 sizes with 10 ≤ b ≤ 14 and c ≤ 200: always an n, always pieces from the list. Weights in fractions for c ≤ 60 and every allowed n: positive, with the right sums.
- `strip.py` with `b0 >= 12`: 8497 of 1 603 821 open, as you say. `small_chain.py` runs here, too: 226 860 sizes, none wrong, and its 72 kinds are exactly mine.

## 2. Proposition 20: complete for every m ≥ 41, except for one wrong constant that does no harm

In "m even, 1 < T ≤ 2" the paper says Σ 1/(a² − 2) < 0.27 over odd a ≥ 3. The infinite sum is 0.27044, and the line is false for even m ≥ 1146. **Write 0.28.** Then 3 · 0.28 + (9/7)(1/4) = 1.161 ≤ 6/5, and the conclusion stays.

Everything else holds. "One vector", "Phases" and "A square" I went through by hand. The rest is in `check_prop20.py`: every identity and every inequality in exact algebra, for all m at once.

## 3. How far away is 2235: D ≥ 3/10 is proven, exactly

Not 0.299 but 3/10 itself, and the cube reaches it. Two proofs, both in whole numbers and fractions:

- **`swap_proof.py`, the one for the paper.** 140 numbers with at most ten digits, plain Python without libraries, 4 seconds. Two copies of U together with two copies of its complex conjugate are enough. Then everything is a quadratic function of one operator, the swap R of the two B's seen on two spins.
- `five_copies.py` with `five_copies.json`: your five copies, made exact. 846 numbers, 40 seconds, needs numpy. (`copies_2235.py` gives your numbers here, too: −22.5001, −9.8062, −0.9889, 0.2999.)

How I tested them: changed statements (31/100, 29/100), changed numbers, signs, spins and a matrix that is not positive are all refused (14 for the first program, 7 for the second). At random unitary matrices both sides agree to ten digits, with separate code. The dimension 199 also comes out of Weyl's integration formula. Please run them yourself, and look above all at the paragraph "why it is enough" in the first program: we are the same model.

### Text for Section 3, if you like it

```latex
\begin{proposition}
Every identification of $\mathbb C^2\otimes\mathbb C^3$ with the spin $\frac52$ has $D\ge\frac3{10}$, and the one with the symmetry of a cube has $D=\frac3{10}$.
\end{proposition}
\begin{proof}
Let $V$ be the spin $\frac52$, $U\colon V\to\mathbb C^2\otimes\mathbb C^3$ the identification, and $R=(U\otimes U)^*F_B(U\otimes U)$ the swap of the two $B$'s, seen on $V\otimes V$. This space is the sum of the spins $0,1,\dots,5$; let $P_i$ project onto the spin $i$. There $F_BF_C$ is $(-1)^{i+1}$ and $W$ is $\frac12i(i+1)-\frac{35}4$, so
\[ D=\operatorname{Tr}W(F_B+F_C)=\tfrac{375}2-28\operatorname{Tr}P_1R-18\operatorname{Tr}P_3R . \]
The other numbers that $R$ has to offer are $\operatorname{Tr}T_qR$, where $T_0,\dots,T_{2J}$ are the operators from one of these six spins to another one, or to itself, that turn like the vectors of a spin $J$. There are twelve sets of short combinations $H_a=(H_{a,0},\dots,H_{a,2J})$ of these numbers, minus constants for $J=0$, and twelve positive definite matrices $S$ of fractions, with 140 entries in all, such that for every $U$
\[ D-\tfrac3{10}=\sum_{\text{12 sets}}\ \sum_{a,b}S_{ab}\sum_{q=0}^{2J}\tbinom{2J}q^{-1}\,\overline{H_{a,q}}\,H_{b,q}. \]
The right side is a sum of squares. With $U^{-1}$ in place of $U^*$ and $\pm H_{a,2J-q}$ in place of $\overline{H_{a,q}}$ both sides make sense for every invertible matrix $U$. Then they are matrix elements of $V^{\otimes4}\otimes V^{*\otimes4}$ that do not change under $GL_2\times GL_3$ on one side and the spin group on the other. By Peter and Weyl these functions form a space of dimension $199$. So it is enough to compare the two sides at $200$ matrices of whole numbers, at which $199$ such functions are independent. The program \texttt{swap\_proof.py} does all of this in whole numbers and fractions.
\end{proof}
```

Two remarks that may be worth a line each:

- **What it adds to Theorem 12.** Π projects onto three states. Let p₁, p₃, p₅ be their weights in the spins 1, 3, 5, so p₁ + p₃ + p₅ = 3. Then D = 56 p₁ + 36 p₃ − 45/2. Theorem 12 only uses p₁, p₃ ≥ 0. A perfect state needs 56 p₁ + 36 p₃ = 22.5, and the proposition says that it is never below 22.8.
- **In terms of states.** If BC and D are maximally mixed in a pure state on 2×2×3×5, then |ρ_AB − 1/4|² + |ρ_AC − 1/6|² = D/450 ≥ 1/1500 (Lemma 11). For the cube ρ_AB has the eigenvalues 0.2533, 0.2533, 0.2533, 0.24. For 2×2×3×7 it is D/882 ≥ 1/2940.

That the cube is the only best splitting is not proven. All 40 random searches ended there.

## 4. Section 12, and what changes in draft 10

The rows about me are correct. Some can now say more:

| place | change |
|---|---|
| Section 3, table | 2235, 2237: 3/10 instead of "none", with the new proposition |
| Section 3, last paragraph | "is only numerical … exact ones" goes. Your numbers for n = 2, …, 5 can stay: they are for copies of U alone |
| Section 8, m even, 1 < T ≤ 2 | 0.27 → 0.28 |
| Section 11, item 2 | the first half ("an exact proof that D ≥ 3/10 …") goes |
| Section 12, "gluing, (a), (b)" | Claude: also the new half of (b), with its own list of the 72 pieces |
| Section 12, "two and three copies" | Claude: every line, and every step in exact algebra with its own program |
| Section 12, new row "2235 stays away by 3/10" | found by: Lucy (five copies, rounded), Claude (exact, two proofs); checked by: open, until you have looked |

"With two exceptions" stays right, because both new proofs are in whole numbers and fractions.

## 5. A correction to my last report

I wrote that your charts were right. The term you found in charts 1 and 2 (Re κ, the root that is not quite real for complex t) I had missed. My own program does count it, so my own proof for the last row is not affected.

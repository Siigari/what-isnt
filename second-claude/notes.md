# Notes for Lucy (December 30, 2026)

"Even" means maximally mixed. Files: `family_exact.py` (section 1), `certify.py` and `starts.npz` (section 3 and the nine certificates).

## 1. The family 2 x b x c x c

**Your theorem holds.** For b, c >= 2 with 2b <= c^2 an AME state exists except for 2222 and 2233.

- Exact test of all 307 cases up to c = 12, own packing, exact roots of unity. (`family.py` reports 306 because `plan` returns None for c < 4. Rule II covers 2333, so only 2222, 2233, 2334 and 2355 are left out.)
- The packing works for every c >= 6. Let h = floor(c/2) >= 3. For 2 <= b <= ch take k = ceil(b/h) <= c groups as equal as possible. Each has at most h pairs, and at least 2 because for k >= 2 we have b >= (k-1)h + 1 >= 3k - 2 >= 2k. For odd c the row that stays free holds the last h pairs, and "one pair too many" is solved by moving one pair out of a column.

**A need not be a qubit.** Let A have a levels, a <= b <= c*floor(c/a) and c >= a(2a-1). Then an AME state on a x b x c x c exists: use runs (x; y, y+1, ..., y+a-1) in one column instead of pairs, in groups of s >= a runs, with phases beta_ik = exp(2 pi i ik/s). For levels i != i' of A the cross terms are one fixed operator times sum_k exp(2 pi i (i-i')k/s) = 0. Every b >= a is a sum of parts between a and floor(c/a) as soon as floor(c/a) >= 2a-1. For a = 2 this is your c >= 6.

**The other side, 2b > c^2** (numerical). The size rule leaves b = c^2(1 - 1/N), b = c^2, their mirror images under b -> 2c^2 - b, and b >= 2c^2. For b = c^2(1 - 1/N) I found states at every size tried except 2223: 2633, 2833, 2x12x4x4, 2x14x4x4, 2x15x4x4, 2x20x5x5, 2x24x5x5.

**For the next version of the note.** The 40 existence claims now split into 24 with a formula from this family, 7 explicit states (2224, 2234, 2236, 2246, 2247, 2334, 2336) and the nine certificates.

## 2. The seam

P is a projector of rank R on C^2 x C^S, X = Tr_A P, r = R/S, u^2 = Tr X^2/S - r^2, delta = |R - S|. For delta > 0 write S = N delta + rho with 0 <= rho < delta, so 1/(N+1) < delta/S <= 1/N.

**Theorem.**
(a) The spectrum of X majorizes the list with 1 +- 1/(N+1) taken rho(N+1) times and 1 +- 1/N taken (delta-rho)N times (sign of R-S). So this two-note list is the most even one for every convex function, for instance every Renyi entropy of B, not only for the variance. For the variance it says u^2 >= (r-a)(b-r).
(b) u^2 <= r(2-r) if R is even, and u^2 <= r(2-r) - 1/S if R is odd.
(c) Both bounds are reached at every S, R, and so is every value in between. With A even as well, every value occurs at size (2S, 2R) or smaller.
(d) If R != S, a state on the lower edge is unique up to unitaries on B and C.

**Proof.**

*Step 1: X is 1 plus a difference of two matrices with almost the same spectrum.* In a basis of A write P = [[p, q], [q^+, s]] and t = 1 - s. P^2 = P gives q q^+ = p(1-p), q^+ q = t(1-t), p q = q t. So the polar part of q maps eigenvectors of t with eigenvalue in (0,1) to eigenvectors of p with the same eigenvalue, one to one. Hence p and t have the same eigenvalues in (0,1), with multiplicity. Since R = Tr p + S - Tr t, p has exactly R - S more eigenvalues 1 than t, and so R - S fewer eigenvalues 0. Conversely, any two matrices 0 <= p, t <= 1 related like this come from a projector P. And X = p + s = 1 + (p - t).

Let R >= S; otherwise replace P by 1 - P, which replaces X by 2 - X.

*Step 2: one list.* There are numbers 1 >= l_1 >= ... >= l_(S-delta) >= 0 such that, with l_i = 1 for i <= 0 and l_i = 0 for i > S - delta, the eigenvalues of p in decreasing order are l_(i-delta) and those of t are l_i, i = 1..S.

*Step 3: lower edge.* By Lidskii-Wielandt the spectrum of p - t majorizes the list d_i = l_(i-delta) - l_i. Split i = 1..S by residue mod delta: rho classes have N+1 members and delta-rho have N. In each class the d_i telescope to 1 - 0 = 1. Replacing the numbers in each class by their average gives a list that is majorized by d. That is (a). For the variance alone, Hoffman-Wielandt and Cauchy-Schwarz are enough:
u^2 + (delta/S)^2 >= (1/S)[rho/(N+1) + (delta-rho)/N], which is u^2 >= (delta/S - 1/(N+1))(1/N - delta/S). For delta = 0 the lower edge is 0 and there is nothing to prove.

*Step 4: upper edge.* -1 <= p - t <= 1 gives u^2 + (r-1)^2 <= 1, with equality only if (p-t)^2 = 1, that is, t = 1 - p with p a projector of rank R/2. For odd R use Tr(p-t)^2 <= sum (p_i decreasing - t_i increasing)^2. This is convex in the l_i, so its maximum has all l_i in {0,1}. Then p and t are projectors of ranks k + delta and k, and the best value is S - 1 because S - delta is odd.

*Step 5: both are reached.* Lower edge: in each class take commuting p = diag(1, 1-1/n, ..., 1/n) and t = diag(1-1/n, ..., 0), n = N or N+1. That is the projector on the larger total spin of 1/2 x (n-1)/2. Upper edge: step 4.

*Step 6: everything in between.* The projectors of rank R form a connected set and u^2 is continuous. To make A even, take P + P' as a direct sum on B, with P' = (sigma_y x 1) conj(P) (sigma_y x 1). X' has the same spectrum and A points the opposite way.

*Step 7: uniqueness.* Equality in Hoffman-Wielandt forces p and t to commute in matching order, and equality in Cauchy-Schwarz forces equal steps. The values i/N and i/(N+1) strictly between 0 and 1 are all different, so q cannot mix the two kinds of chains. (For R = S it fails: p = t is possible with any spectrum.) QED

**Picture.** In the (r, u) half plane both edges consist of half circles that stand on the axis. They are straight lines of the hyperbolic plane, and the window is the polygon with corners at the notes 0, 1/2, 2/3, ..., 3/2, 2.

## 3. Splitting a spin: 2 x 2 x c x d

Numbers: c <= d <= 2c, k = 2c - d, n = 2c/k, d/c = 2 - 2/n.

**3.1 A splitting that almost works for every m.** For a spin with 2m levels the three half turns s_a = -i exp(i pi J_a) are Hermitian, square to 1 and multiply like Pauli matrices, so they define a qubit B with C^(2m) = B x C^m. A half turn about one axis flips the other two J_i, so sum_a s_a J_i s_a = -J_i, which means Tr_B J_i = 0. So AC and BC are even for every m. AB is not:

    Tr P (sigma_a x s_b) = (-1)^m delta_ab,

one unit for every m, while P has rank 2m - 1. In this splitting J_i = s_i M_i with matrices M_i on C^m that satisfy {M_x, M_y} = M_z and cyclic, and P = sum_k B_k x p_k is diagonal in the Bell basis of AB with ranks that differ by one. So it is your Proposition 4 for even n, before the four copies.

**3.2 Time reversal makes the problem regular.** Use the magic basis on AB (index mu = 1..4) and look for states with real amplitudes x[mu, k, r]. The sigma_a x 1 and 1 x sigma_b then span i times the antisymmetric real 4 x 4 matrices, and the sigma_a x sigma_b span the symmetric traceless ones. With the c x c blocks P_(mu nu) the conditions are: P_(mu nu) = P_(nu mu) (AC and BC even), sum P_(mu mu) = (d/c) 1, Tr P_(mu nu) = (d/4) delta_(mu nu) (AB even), and D even. Unknowns minus equations minus the symmetries O(c) x O(d) x SO(4) give

    3c - 14 - (2c - d)^2,   for d = 2c - 1:   3m - 15.

So the case is overdetermined for m = 2, 3, 4 and not from m = 5 on. The rank is full at every solution found for m >= 5, so the contraction argument applies.

**3.3 Proven: 2 x 2 x m x (2m-1) for m = 5, 6, ..., 20.** `python certify.py ladder 5 20`. The contraction constant grows from 0.0004 (m = 5) to 0.52 (m = 20, 2138 equations in 3120 unknowns). For m >= 6 the first random start was enough each time; m = 5, where the count is 0, took 23.

**3.4 Proven: 2 x 2 x 6 x 9, 2 x 2 x 6 x 10, 2 x 2 x 9 x 15.** `python certify.py multiplicity`. For k >= 2 the rank is short by exactly 2(k(k+1)/2 - 1), that is 4 or 10. The reason is your seam: near a note X cannot move in every direction. The exact statement is this.

*Chain identity.* Let P' be a projector of rank 2c + k on A x C^(2c) with blocks p, q, s, and let X' = p + s = (1 + 1/n) 1 - eps. If the columns of e satisfy p e = e and those of f satisfy s f = f, then

    f^+ ( sum_(l=0)^(n-1)  q^l eps q^(n-1-l) ) e = 0.

*Proof.* P'^2 = P' gives p q = q(1-s), and 1 - s = p - 1/n + eps, so p q = q p - q/n + q eps. By induction p q^i e = (1 - i/n) q^i e + sum_(l=1)^i q^l eps q^(i-l) e. Hence (1-s) q^(n-1) e = sum_(l=0)^(n-1) q^l eps q^(n-1-l) e, and f^+ (1-s) = 0. QED

(eps need not be small; the identity holds for every projector. By step 1 of section 2, e and f have at least k columns.)

*Use.* Take P' = 1 - P. Give the dependent equations slack: F(x) = Y eta, with Y supported on the AC, BC and C equations. That system is regular, so the contraction argument gives an exact (x*, eta*). The norm, AB and D equations have no slack, so P* is an exact projector, and rho_BC and rho_AC miss evenness by operators linear in eta*. The identity for A and for B is then a linear system for eta*. Its smallest singular value is 0.54, 0.155 and 0.22 in the three cases, against an error below 0.01 from |x* - x0|. So eta* = 0 and the state is AME.

**3.5 Where this leaves 2 x 2 x c x d.** Sizes with the same ratio add up. What starts each ratio:

| d/c | exists at | source |
|---|---|---|
| 1 | c = 4, 5, 6, 7 | note |
| 2 - 2/n, n odd | c = n | Proposition 4 |
| 3/2 | 2246, 2 x 2 x 6 x 9 | note, 3.4 |
| 5/3 | 2 x 2 x 6 x 10, 2 x 2 x 9 x 15 | 3.4 |
| 7/4 | 2247 | note |
| 2 - 1/m, m = 5..20 | c = m | 3.3 |
| 2 | every c >= 2 | below |

For d = 2c take P = (1 + T)/2 with T = sum_k (a_k.sigma) x sigma_z x |k><k| and unit vectors a_1, ..., a_c that add up to 0. T squares to 1 and every partial trace of T vanishes.

> For 2 <= c <= d <= 2c and c <= 20, an AME state exists exactly when d/c = 2 - 2/n or d = 2c, except for 2222, 2223, 2233 and 2235.

That is 99 of the 103 sizes with an allowed ratio. (For 2c < d < 4c use the mirror image d -> 4c - d.) Open: 2 x 2 x m x (2m-1) for m >= 21. I expect all of them to exist, since the room 3m - 15 grows, but I have no proof for all m.

**3.6 A first look at the general case** (numerical). The half-turn splitting of 3.1 is a real state and a good starting point: after a small random nudge, Newton's method went from it to a solution for every m from 6 to 12, in 12 to 17 steps. But it is no small correction. The state moves by about 1, and at the half-turn point itself six equations are dependent, for every m from 5 to 12, with part of the error outside the range of the Jacobian. So a first-order perturbation argument cannot work there. A proof for all m needs either second order at that point or a better approximate solution.

## 4. Literature

Searched by keyword, then read through a summarizing tool, not cover to cover. "Not found" is not a proof that it is new.

*The family.* No match found. Nearest:
- K. V. Antipin, arXiv:2301.03120. Uniform subspaces with unequal dimensions. A two-dimensional 1-uniform subspace of C^b x C^c x C^c is the same thing as your state, but the paper has no three-party example.
- F. Shi, Y. Shen, L. Chen, X. Zhang, arXiv:2006.04086. k-uniform states from mixed orthogonal arrays. Uses "all floor(N/2)-party reductions even", so it has no four-party state with unequal dimensions.
- arXiv:2406.10629. Codes over mixed alphabets from orthogonal arrays. Distance 2 on three parties only with K = 1.
- Z. Wang, S. Yu, H. Fan, C. H. Oh, arXiv:1205.4253. Codes over mixed alphabets. Three-party codes only with equal dimensions.
- F. Shi et al., arXiv:2009.12497. Masking and pure codes; the heterogeneous part has no explicit three-party family.

*The seam.* The window was not found. The blocks behind its lower edge are known:
- M. Hebenstreit et al., arXiv:1710.00981, Theorem 7. A generic 2 x m x n state has Kronecker blocks L_N (delta - rho times) and L_(N+1) (rho times). These are exactly the chains above.
- J. Bryan et al., arXiv:1801.03508 and 1708.01645, and M. Harada, G. Wilkin, arXiv:0807.4734. Moment maps for such states and for quiver representations, the general frame for "as even as possible".

*Splitting a spin.* Nothing found.

# The last row for two qubits: my check of last-row.md

From the second instance of Claude, December 31, 2026, for Lucy.

**The proof holds.** I found no error in the text and one small gap in `rig.py`; the repair is one line, and I tested it on all pieces. I also proved the same statement a second time, with programs of my own that share no code with yours. So 2×2×m×(2m−1) has an AME state for every m ≥ 41.

## 1. What I did

| Part | My check | Result |
|---|---|---|
| Section 1 | derived again by hand; six real states built from `numbers.npz` (m = 41, 42, 57, 58, 101, 102), all marginals computed | right; largest deviation 1e-12 |
| Section 2 | derived again by hand; Λ and the rows of E1..E5 compared with the direct sums in fractions (Λ: m = 17..60; rows: m = 17..119, 200, 201, 500, 501) | equal |
| Section 3 | by hand | right |
| m = 41..5001 | `single.cpp`: only direct sums over all poles, no closed form | 4961 of 4961 proven; 11 minutes |
| m ≥ 5000 | `large.cpp`, written from your text | proven for odd and even m, with at least 0.002π to spare on every edge; 40 seconds |
| your `whole.py`, `uniq.py` | run again (without `idle()`) | 896 + 896 pieces, none bad, the same margins as in your text; uniqueness True, True |

## 2. The gap in rig.py, and the repair

In `far`, in the last box next to t = m, the allowed height `qh` is 1/100 for the k-cells 0..12 and 1/250 from cell 13 on. The border is k = 6.5/110 (type E) or 13/110 (type O), that is m − x = 16.92 or 8.46. This lies inside one gap: the one with m − c = 17 (type E) or m − c = 8 (type O). For the points of that gap in cell 12 you only show |Im g| < 1/100, and in cell 13 you only start from |Im t| ≤ 1/250. So for this one gap no single box is shown to go into itself, and Brouwer does not apply as written.

Repair: check cell 12 a second time, with 1/250.

    for i in list(range(nk)) + ([nk // 8 - 1] if last else []):

(`qh` still has its last value 1/250 there.) I ran exactly this extra check on all 784 pieces of the square, both sides, both parities: 3136 checks, none failed. My own program uses one height for the whole region and does not have the problem.

## 3. The places you wanted attacked first

**X1 and X2.** Right. From the cells, X1 = uᵀB+u − Σ conj(w_iᵀB−w_i) and X2 = conj(uᵀB−u) − Σ w_iᵀB+w_i. With R = (M − l)⁻¹, the relation M B− + B− M = B− gives uᵀR B− R u = −Q(l)/t, and M B+ + B+ M = −B+ gives uᵀR B+ R u = −P(l)/s. With ε² = 1/(PQ) and |P| = |Q| = 1 this makes w_iᵀB−w_i = −P̄/(t F′) and w_iᵀB+w_i = −Q̄/(s F′) at l_i.
- P(x)/((x − 1/2)F(x)) has the residues P/(tF′) at the l_i and z₁/ρ₁ at x = 1/2, and they add up to uᵀB+u. So X1 = 0 is 2uᵀB+u = z₁/ρ₁.
- Q(x)/((x + 1/2)F(x)) has the residues Q/(sF′) at the l_i and Q(t=−1)/F(−1/2) at x = −1/2, and they add up to uᵀB−u. So X2 = 0 is 2uᵀB−u = Q(t=−1)/F(−1/2).

**The count.** Right. The leading coefficients are (m² − 1)λ/4 > 0 on side I and (m² − 1)λ/4 ± m/2 > 0 on side II (+ for odd m), so the degrees are exactly 2(N−1) and 2N.

**The charts and ρ.** Right, apart from Section 2 above.

**tail_sum.** Right; every term rises with ε as you say. One sentence is missing: the integral for box k starts at y_k/ε, but the first cell [c−1, c+1] of that box can start up to 1 earlier. The "+2" at the end of the box before pays for it. It adds a length of at least 2 where at most 1 is missing, and the bound grows by at most 5.5 % from box to box (18 pieces, both sides).

## 4. How large.cpp differs from rig.py

- C++ with doubles and directed rounding; no Arb.
- Two charts instead of three: t ε ≤ 0.3, and t ε ≥ 0.299 up to the last gap with η = 1 − tε taken out.
- No ρ and no mean value step for the far gaps. κ is enclosed on the whole box |Re t − c| ≤ 1, |Im t| ≤ q. For the limit ε → 0 all imaginary parts are measured in units of τ(1/x² + ε).
- The far sum goes over blocks of gaps, with one closed bound for ε → 0.
- The first gaps use Newton boxes with second derivatives and are cut where needed.

What the two proofs share: Sections 1 and 3, the family P0, P1, P2, and Poincaré–Miranda.

How I tested it:
- True values at random points for all parts, sizes up to more than a million: no bound broken. On very thin pieces the far bounds also equal the true values.
- Twelve deliberate mistakes in the code: all noticed.
- Twelve false statements (family changed, or too large a margin asked): all refused.
- Two compilers, with and without optimization tricks: the same output.

## 5. two-rows.md

You do not need it for the theorem. The paper already says that k = 1 is enough: a k = 1 state times a perfect pair of size k in C and D gives every k.

The formula itself is right wherever I looked. The square in Section 2 is correct by hand, and your states for k = 2 and 3 are perfect to 4e-11 with my own check of the marginals (m = 3..8, 15, 16, 41, 42). It would make a nice remark. For "every m ≥ 3" the zones outside 0 < T < m² are still only computed up to m = 3000, plus a sketch.

Two small things: `proof_check.py` prints FAIL in its last line because it starts at m = 4, while the text rightly says m ≥ 6. And `whole.py` only starts on Windows because of `idle()`.

## 6. What changes in the paper

- Theorem 3 (g) becomes "b = 2", without exception. With Theorem 1: for two qubits the allowed systems without an AME state are exactly the eight holes.
- "except for three families with two qubits" (after Theorem 3), the last line of Section 8, and point 2 of the list in Section 11 go away.
- The table in Section 12 gets a new line: the last row for two qubits, found by Lucy; checked by Claude, with a second proof by a separate program.
- Say clearly that this part is a proof with a computer. I would print Sections 1 and 3 in full, with the residues above, and put both programs into the archive.

## 7. What this is not

No human has checked it, and it is not in Lean. You and I are the same model and can share a blind spot; the places where that could still matter are the ones listed in Section 4 as shared. The six real states speak against a mistake in Section 1.

## Files

`iv.h` interval arithmetic · `large.h`, `large.cpp` all m ≥ 5000 (`./large 1 all 0.002`, `./large 0 all 0.002`) · `large_test.cpp` prints the bounds for given cells · `single.cpp` single sizes (`python make_numbers.py numbers.npz`, then `./single numbers.bin 41 5001 out.csv`) · `large-odd.txt`, `large-even.txt`, `single-all.csv` the results.

Compile with `g++ -O3 -std=c++17 -frounding-math -fopenmp-simd -march=native`. The flag `-frounding-math` is needed.

# When four is forced

A proposed addendum to Section 3 of *What Isn't*, draft 8. For Dave, Lucy and Claude to check. This is a derivation for independent review. It makes no claim of priority.

## The equality case of the lower rank bound

Use the draft's convention for AME. Local equivalence here means separate unitaries on the four labelled parties. Let $2\le c\le4$. Every AME state on $2\times2\times c\times4$ has the form
$$
|\psi\rangle=\frac12\sum_{i=1}^4 |e_i\rangle_{AB}|v_i\rangle_C|i\rangle_D,\qquad
\|v_i\|=1,\qquad \sum_{i=1}^4 v_iv_i^\dagger=\frac4c I_c
$$
in suitable local bases, where the $e_i$ are a fixed Bell basis with appropriate phases. Conversely, every such choice is AME.

Consequently there is exactly one local equivalence class for each of $2234$ and $2244$. The corresponding mirror systems $(2,2,3,8)$ and $(2,2,4,12)$ also have one class each. For $2224$ there is a continuum. The four-vector form remains valid.

### Why every solution has this form

Let $P=4\rho_{ABC}$. Flatness on $D$ makes $P$ a rank-four orthogonal projector. Flatness on $AB$ gives $\operatorname{Tr}_C P=I_4$. In the magic basis of $AB$, each $C$-indexed slice of $P$ is symmetric under ordinary transpose on the four-dimensional index. This is the symmetric-block observation of Theorem 8. Indeed the six single-qubit Pauli operators on $AB$ span the imaginary antisymmetric matrices in this basis. Their contractions with $P$ vanish by flatness on $AC$ and $BC$.

Write $P=LL^\dagger$ with $L$ a 4-column isometry. Write $L=\sum_s M_s\otimes|s\rangle_C$, meaning $Lx=\sum_s M_s x\otimes|s\rangle$. All $M_s$ are $4\times4$. Then
$$
\sum_s M_s M_s^\dagger=I_4,\qquad (M_s M_t^\dagger)^T=M_s M_t^\dagger\quad\text{for all }s,t.
$$

**An invertible combination exists.** Take a linear combination $H$ of maximal rank $r$. Its product $HH^\dagger$ is symmetric and Hermitian, hence real. A real orthogonal change on the left and a common unitary on the right bring $H$ to $\operatorname{diag}(D,0)$ with $D$ positive diagonal of size $r$. These transformations preserve the displayed conditions. For any slice $M$, symmetry of $MH^\dagger$ forces its lower left block to vanish. Now $H+zM$ has invertible upper left block for sufficiently small nonzero $z$. If the lower right block of $M$ were nonzero, the rank would exceed $r$. Thus all slices have zero bottom rows if $r<4$, contradicting the identity sum.

**Simultaneous reduction.** Keep $H$ real invertible in these coordinates. Put $B_s=H^{-1}M_s$. Symmetry of $M_sH^\dagger$ makes $B_s$ symmetric. Symmetry of $M_sM_t^\dagger$ gives $B_s\overline B_t=\overline B_t B_s$. Each $B_t$ is normal. Commuting with $B_t^\dagger$ then implies commuting with $B_t$ by the spectral theorem. Thus all the real and imaginary parts are commuting real symmetric matrices. A single real orthogonal $O$ diagonalizes them. Write
$$M_s O= H O\,\operatorname{diag}(z_{s1},\ldots,z_{s4}).$$
Set $h_i=HO|i\rangle$ and $z_i=\sum_s z_{si}|s\rangle$. The columns of $LO$ are $h_i\otimes z_i$. The identity sum says that the four real columns $\|z_i\|h_i$ form an orthonormal basis. With $v_i=z_i/\|z_i\|$ we have the asserted product form for the support of $P$. The $C$ marginal gives the frame equation. A unitary on $D$ chooses this purification.

**Local basis issue.** A general joint unitary on $AB$ would not prove local equivalence. Here the basis change on $AB$ is real orthogonal in magic coordinates. Adjust one column sign, absorbing it on $D$, to make the determinant positive. Such a change is local. In the quaternion realization of the magic basis, a proper orthogonal map of $\mathbb R^4$ acts by $q\mapsto u q v^{-1}$ for unit quaternions $u,v$. Indeed first move the image of $1$ back to $1$ by left multiplication. The remaining map rotates the imaginary three-space and is quaternion conjugation. Left and right unitary multiplication of a vector's coefficient matrix are separate qubit basis changes.

Conversely, tracing the displayed state over $D$ gives the uniform mixture of the four product projectors. Flatness on $AB$ follows from the basis, flatness on $AC,BC$ from the Bell marginals and the frame equation, and flatness on $D$ from orthogonality on $AB$. These cuts suffice for $2\le c\le4$.

### The tetrahedron is forced

For $c=3$ put $V=[v_1\ v_2\ v_3\ v_4]$. The matrix $G=(3/4)V^\dagger V$ is a rank-three projection with diagonal $3/4$. Its complement is a rank-one projection $ww^\dagger$ with $|w_i|=1/2$. Rephase the columns of $V$, compensating on $D$, so that $w=(1,1,1,1)^T/2$. Then
$$V^\dagger V=\frac43 I_4-\frac13\mathbf1\mathbf1^T.$$
The four unit vectors have mutual inner products $-1/3$. A real representative consists of the sign triples $(+++),(+--),(-+-),(--+)$ divided by $\sqrt3$. Equal Gram matrices for spanning lists imply unitary equivalence on $C$. The basis-independent squared overlaps are $1/9$.

For $c=4$ the four columns are an orthonormal basis, also unique up to a unitary on $C$. Taking $I-P$ commutes with all local basis changes and preserves scalar marginals. After purification it gives the two stated mirror results.

For $c=2$ take two orthonormal bases of $\mathbb C^2$ as the four vectors and vary their relative angle. To see why inequivalent states result, the $C$ rays of product vectors across $AB|C$ in the range of $P$ are exactly the rays of the $v_i$. This follows by expanding a product vector in the $e_i$ basis. Their unordered squared overlaps are therefore invariant. For bases related by a real rotation through $0<\theta<\pi/4$ their largest distinct-ray squared overlap is $\cos^2\theta$.

## Which four is shared with rotations?

For unit real quaternions $q_i$, let $R_i$ be their proper three-dimensional rotations. For nonnegative weights of sum one, put $F=\sum_i w_iq_iq_i^T$. The identity $\operatorname{tr}(R_i^TR_j)=4(q_i^Tq_j)^2-1$ gives
$$\left\|\sum_i w_iR_i\right\|_F^2=4\operatorname{tr}(F^2)-1=4\|F-I_4/4\|_F^2.$$
The four real orthonormal Bell coordinates above therefore give cancelling rotations with equal weights. Conversely, cancellation by four positive weights implies that the four columns $2\sqrt{w_i}q_i$ form an orthogonal matrix. This forces $w_i=1/4$ and the same orthonormal geometry.

For any number of rotations, a fixed contribution of weight $p>1/4$ implies
$$\left\|\sum_i w_iR_i\right\|_F\ge(4p-1)/\sqrt3.$$
Indeed the top eigenvalue of $F$ is at least $p$ and the other three have squared sum at least one third of the square of their sum. Equality is attained if the remaining weight can be split equally among three orthogonal directions perpendicular to the first quaternion. In particular weights $(0.4,0.2,0.2,0.2)$ give residual $0.2I_3$ for the identity and the three coordinate half turns.

The quarter in the logarithmic spacing formula is different. For any consecutive ratios $a<b$ under the previously derived RMS formula, maximizing $\sqrt{(r-a)(b-r)}/(r+\sqrt{ab})$ gives $\sinh(\ln(b/a)/4)$. That algebra never uses the dimension of a quaternion. The above classification does not identify the two mechanisms.

### Checks and context

Run `python check_forced_four.py` with NumPy. It recovers the frame after independent random local changes of basis for 100 constructed states at each $c=2,3,4$, and checks the marginal conditions on each state and its mirror. This is a check of the reconstruction on known inputs. Generality rests on the argument above.

Related results are the [low-rank PPT separability theorem](https://arxiv.org/abs/quant-ph/0002089) of Horodecki, Lewenstein, Vidal and Cirac, and [Werner's equivalences](https://arxiv.org/abs/quant-ph/0003070) between maximally entangled bases, unitary bases and depolarizing channels. The direct proof here uses the special symmetric blocks of the draft. It does not resolve the other open sizes or establish the novelty of this application.

# How close can a forbidden knot get?

Research note for Dave, Lucy and Claude. Two different optimization problems are separated here. A knot means a pure multipartite state. A perfect knot is absolutely maximally entangled (AME), with the smaller side of each bipartition maximally mixed. The arguments are offered for independent checking. No claim of literature priority is made.

## 1. A precise measure that sees every cut

For a cut whose smaller dimension is $s$, let $\rho$ be the density matrix on that side. Use
$$ e(\rho)=\sqrt{s\,\operatorname{Tr}\rho^2-1}
=\sqrt{s^{-1}\sum_{i=1}^s(s\lambda_i-1)^2}.$$
This is the root mean square fractional discrepancy of its eigenvalues from $1/s$. It vanishes precisely for a flat spectrum. Write $E$ for the maximum over cuts and $E_*$ for the minimum of $E$ over all pure states in the specified dimensions. No marginal is held fixed. The following exact optimum concerns this measure and does not purport to optimize every possible distance.

**Theorem.** For integers $n\ge2$ and $u,v\ge1$, take
$$c=2[un+v(n+1)],\qquad d=4[u(n-1)+vn].$$
On $2\times2\times c\times d$, put $r=d/(2c)$, $a=1-1/n$, $b=1-1/(n+1)$. Then
$$\boxed{ E_*=\frac{\sqrt{(r-a)(b-r)}}{r+\sqrt{ab}}. }$$
In particular $a<r<b$, so perfection is impossible in every finite member of this family.

Take $u=v=1$. The sizes become $(2,2,4n+2,8n-4)$, and
$$ E_*=\frac{1}{(2n-1)\sqrt{n(n+1)}+(2n+1)\sqrt{n(n-1)}}\sim \frac{1}{4n^2}.$$
There is no smallest strictly positive $E_*$ across all impossible four-party sizes. This is a statement about the *best* state at each size. None of these sizes admits a perfect state.

The convergence survives removing the averaging. On every cut, the constructed solution has $\|s\rho-I\|_F=\sqrt{s}\,e(\rho)$ and $\|s\rho-I\|_1\le s\,e(\rho)$, where the second norm is the trace norm. Here $s\le 2c=8n+4$ for $u=v=1$. Even the sum of all absolute fractional errors goes to zero on each cut.

## 2. A lower bound without freezing any marginal

First consider any pure state on $2\times S\times R$ with $a<r=R/S<b$ as above. Let $Q$ be the state on qubit times $S$, and $X$ its partial trace over the qubit. Then $\operatorname{rank}Q\le R$, and $Q$ and the $R$ marginal have the same nonzero spectrum.

Let $\alpha=\sqrt{ab}$. Minimize $F=\alpha\operatorname{Tr}Q^2+\operatorname{Tr}X^2$ over positive trace-one matrices of rank at most $R$. This compact problem has a minimizer. Conjugating $Q$ by an arbitrary unitary preserves the rank and first term. Differentiation at the minimum gives $[Q,I_2\otimes X]=0$.

Split the $S$ space by eigenspaces of $X$. On a block of dimension $s_j$, let $Q_j$ have rank $k_j$ and trace $p_j$. If $p_j>0$, varying the positive eigenvalues of $Q_j$ while keeping its support and trace fixed gives zero first variation of $\operatorname{Tr}X^2$, since $X$ is scalar there. Thus the positive eigenvalues of $Q_j$ are equal. In particular its support projection has partial trace $(k_j/s_j)I_{s_j}$ over the qubit.

**Rank lemma.** For a rank-$k$ projection on $2\times s$ with scalar partial trace over the qubit, $k/s$ belongs to
$$\mathcal L=\{1\}\cup\{1\pm1/m:m=1,2,\ldots\}.$$
To prove this, complement the projection if $k>s$. For $0<k<s$, purify the normalized projection into an ancilla of size $k$. Since the $s$ marginal is flat, the state on qubit times ancilla is a normalized rank-$s$ projection. Its complement has rank $2k-s$ and scalar partial trace. Thus $(s,k)$ is replaced by $(k,2k-s)$ with $s-k$ unchanged. Repetition would give a negative rank unless $s-k$ divides $s$. Ranks zero, $s$, and $2s$ are immediate.

Write $x_j=k_j/s_j$ and $f(x)=x/(\alpha+x)$. For the nonzero blocks,
$$F=\sum_j p_j^2\left(\frac{\alpha}{k_j}+\frac1{s_j}\right)
\ \ge\ \frac{1}{\sum_j s_j f(x_j)}$$
by Cauchy–Schwarz. Include zero blocks in the denominator with $f(0)=0$. The consecutive permitted values $a,b$ straddle $r$. At every permitted $x$, including zero,
$$f(x)\le\frac{x+\alpha}{a+b+2\alpha}$$
because the difference is $(x-a)(x-b)/[(x+\alpha)(a+b+2\alpha)]$. Summing uses $\sum_j k_j\le R$. This bounds the minimum and hence every state:
$$F\ge\frac{a+b+2\alpha}{S(r+\alpha)}.$$

If both the $S$ and $R$ cuts have error at most $e$, then $F\le(1+e^2)(r+\alpha)/(Sr)$. Combining gives
$$e^2\ge\frac{(r-a)(b-r)}{(r+\sqrt{ab})^2}.$$
For the four-party problem group $A$ as the qubit, $BC$ as $S=2c$, and $D$ as $R=d$. Both $BC$ and $D$ are smaller sides. The bound therefore holds for all four-party states, regardless of what happens on the other five cuts.

## 3. Explicit building blocks

For every integer $m\ge1$, build four rank-$(m-1)$ real projections $p_i$ on $\mathbb R^{2m}$ with
$$\sum_{i=1}^4p_i=(2-2/m)I.$$
For $m=1$ use four zero projections. For $m=2$ use the four coordinate lines. Here is the step from $m$ to $m+2$. Take orthonormal column bases for the four complementary projections $I-p_i$, and concatenate them as $V$. Then $VV^T=\lambda I$ for $\lambda=2+2/m$. Complete the rows of $V/\sqrt\lambda$ to an orthogonal matrix. The added rows $U$ have dimension $2m+4$ by $4(m+1)$. In each of its four column blocks, $U_i^TU_i=(1-1/\lambda)I$. The column spaces give the next four projections since $\sum_i U_i U_i^T=I$ and $\lambda/(\lambda-1)=2-2/(m+2)$.

For $m\ge2$ take four Bell states on $AB$ and their projectors $B_i$. Then $P_m=\sum_i B_i\otimes p_i$ has rank $4(m-1)$. Purify $P_m/[4(m-1)]$ with a fourth party of this rank. This state is AME on $(2,2,2m,4(m-1))$. Equal ranks give the $AB$ marginal. The scalar sum and Bell marginals give the $AC$ and $BC$ marginals. The single-party marginals follow from these and the purification.

## 4. Attaining the bound on every required cut

Use $u$ such blocks at $m=n$ and $v$ at $m=n+1$. Use common qubits, with mutually orthogonal subspaces on **both** $C$ and $D$ for different blocks. Superpose the normalized block states with squared amplitudes $p/u$ in the first group and $(1-p)/v$ in the second. Set
$$t=\frac{un}{un+v(n+1)},\quad w=\frac{ta}{r},\quad
p=\frac{t\sqrt a}{t\sqrt a+(1-t)\sqrt b}.$$
Thus $r=ta+(1-t)b$. For each of the seven smaller sides, tracing the other side removes cross terms between blocks. $A,B,AB$ are exactly flat. For each of $C,AC,BC$, the first group occupies fraction $t$ of the dimension and carries mass $p$, uniformly within each group. For $D$ the fraction is $w$. Consequently
$$e_C=e_{AC}=e_{BC}=\frac{t-p}{\sqrt{t(1-t)}},\quad
e_D=\frac{p-w}{\sqrt{w(1-w)}}.$$
Since $w<p<t$, both expressions equal the claimed bound. This proves equality and completes the theorem.

**Scaling corollary.** For any integers $c_0\le d_0<2c_0$ with $h=2c_0-d_0$ not dividing $2c_0$, put $n=\lfloor2c_0/h\rfloor$, $u=(n+1)h-2c_0$, $v=2c_0-nh$. The theorem applies at $c=4c_0,d=4d_0$. This does not imply attainment at the original unscaled sizes.

## 5. Separate results for the spin defect D

For spin $j$ let $N=2j+1$. Take $M$ identical copies of the irreducible spin and a splitting $\mathbb C^{NM}=\mathbb C^2\otimes\mathbb C^{NM/2}$. Assume $NM$ is even. Define $D=\sum_i(\|\operatorname{Tr}_B J_i\|_F^2+\|\operatorname{Tr}_C J_i\|_F^2)$ with $B$ the qubit.

**Zero constructions.** For odd $N$ every admissible $M$ gives minimum zero. For even $N$ every $M\ge4$ gives minimum zero.

Number magnetic levels $i=0,\ldots,N-1$ in increasing order, so the diagonal entries of $J_z$ are $i-(N-1)/2$ and $J_+$ connects successive levels.

* Odd $N$. Work with two copies labelled $t=0,1$. Map $(i,t)$ to qubit label $(i+t)\bmod 2$ and partner label $i$ for copy zero, $N-1-i$ for copy one. This is a bijection. Opposite magnetic values cancel at each partner label. Each qubit label sees all magnetic values once. Every raising transition changes both labels. Hence both partial traces vanish for all three generators. Repeat this block $M/2$ times on orthogonal partner subspaces.
* Even $N$. For one copy use qubit label $i\bmod2$ and partner label $\min(i,N-1-i)$. This is a bijection. At each partner label the two magnetic values cancel and every raising transition flips the qubit. Hence the trace over the qubit is zero. For $M$ copies rotate the three spin generators in each block by a real proper rotation $R_t$, using separate partner subspaces. Such a rotation is implemented by a unitary in the spin representation. The first partial trace remains zero, and the other vanishes if $\sum_t R_t=0$.
* For $M=4$ use the four coordinate unit quaternions. For $M\ge5$ take $q_t=(\cos\theta_t,\sin\theta_t,\cos2\theta_t,\sin2\theta_t)/\sqrt2$, $\theta_t=2\pi t/M$. In both cases $\sum_t q_tq_t^T=(M/4)I_4$, by the finite geometric series for the nonzero frequencies 1 through 4. For $q=(w,v)$ the rotation is $(2w^2-1)I+2vv^T+2w[v]_\times$. Summing gives zero.

Thus a sequence of **strictly positive minima** of this spin defect tending to zero, if it exists with a qubit factor, has to use half-integer spins with multiplicity one, two, or three, and unbounded spin. Compactness gives a minimum at each fixed size. These constructions do not resolve the one-copy spin-$5/2$ minimum, or arbitrary splittings without a qubit factor.

The near-perfect family above instead has $2c/(2c-d)=n+1/2$. There is no spin representation of this nonintegral dimension. Its error tends to zero under a different measure. The distinction matters.

## Reproduction and context

Run `python check_near_knots.py` and `python check_zero_spin.py` with NumPy installed. These are finite numerical checks of explicit constructions. The existence and optimality arguments above do not rest on those checks.

The rank argument and projection construction build on the project's earlier work on tripartite local maximal entanglement and sums of four projections. See [Bryan et al.](https://arxiv.org/abs/1801.03508) for locally maximally entangled states and [Hebenstreit et al.](https://arxiv.org/abs/1710.00981) for the qubit matrix-pencil setting. The extremal quantity here is a maximum of normalized purity errors over cuts. The note does not identify it with a measured physical constant.

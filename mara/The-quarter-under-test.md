# The quarter under test

A research note for Dave and Lucy. This is a proposed proof for independent review. It makes no claim about publication priority or physical constants.

**Result.** The quarter survives a change of local dimension if the error is scaled by the logarithmic spacing of consecutive allowed ratios. It is the asymptotic ceiling for every power mean from 1 through 3. For every power above 3 there are families above the ceiling. At equal limiting shares, the quarter survives for all these means, even the maximum.

## 1. What we measure

For each bipartition of a pure state take the smaller side, with dimension $s$ and density matrix eigenvalues $\lambda_i$, including zeros. Equal sides have the same spectrum. Define
$$e_p=\left(\frac{1}{s}\sum_i|s\lambda_i-1|^p\right)^{1/p},\qquad
e_\infty=\max_i |s\lambda_i-1|.$$
Use $1\le p\le\infty$. Let $E_p^*$ be the minimum over pure states of the largest $e_p$ among the cuts. Every cut counts, and the optimizing state can depend on $p$. The case $p=1$ is twice the trace distance to the flat state. The case $p=2$ is the earlier RMS error.

Choose an integer $k\ge2$ and set
$$z_0=0,\quad z_1=1,\quad z_{j+1}=kz_j-z_{j-1}.$$
Fix $n\ge2$ and positive integers $u,v$. Write
$$S=u z_n+v z_{n+1},\quad R=u z_{n-1}+v z_n,\quad
a=\frac{z_{n-1}}{z_n},\quad b=\frac{z_n}{z_{n+1}},\quad r=\frac RS.$$
Then $z_n^2-z_{n-1}z_{n+1}=1$ by induction and $a<r<b$. Define
$$t=\frac{u z_n}{S},\qquad w=\frac{u z_{n-1}}R=\frac{ta}r,\qquad r=ta+(1-t)b.$$
Here $0<w<t<1$. Put
$$h_p(x)=[x^{1-p}+(1-x)^{1-p}]^{-1/p},\qquad h_\infty(x)=\min(x,1-x).$$

**Exact theorem.** On both triples $(k,S,R)$ and quadruples $(k,k,k S,k^2 R)$,
$$\boxed{E_p^*=\frac{t-w}{h_p(t)+h_p(w)}.}$$
The formula is strictly positive. Every integer pair $S,R$ with $a<R/S<b$ has this parametrization since $u=S z_n-R z_{n+1}$ and $v=R z_n-S z_{n-1}$. For quadruples the stated dimensions include scale factors. Attainment for arbitrary smaller quadruples is not claimed.

## 2. Two subspaces force the error

We give the argument directly. Take $k$ linear maps $T_i$ from a space of dimension $s$ into one of dimension $q$. If $q/s<z_n/z_{n+1}$, then there are a nonzero subspace $V$ and a subspace $W$ containing all $T_i V$ with
$$\dim W/\dim V\le z_{n-1}/z_n.$$

To see this, stack the maps into $T$ with target $\mathbb C^k\otimes\mathbb C^q$. A kernel gives the claim with $W=0$. This covers $n=1$ by dimension. Otherwise take the quotient of the stacked target by the image of $T$. Its dimension is $kq-s$. The $k$ coordinate inclusions of the $q$-space followed by this quotient have dimension ratio
$$(kq-s)/q<k-z_{n+1}/z_n=z_{n-1}/z_n.$$
Apply the preceding step of induction to obtain a nonzero $W$ in the $q$-space mapping into a common quotient subspace of dimension at most $(z_{n-2}/z_{n-1})\dim W$. Thus the kernel of the quotient restricted to $\mathbb C^k\otimes W$ has dimension at least $(k-z_{n-2}/z_{n-1})\dim W$. Taking its preimage under the injective stack gives $V$ as required.

For a triple of dimensions $(k,S,R)$, iterate this lemma on the quotient spaces by $V,W$, enlarging the subspaces by inverse images. Each step adds positive source dimension at target-to-source ratio at most $a$. Stop when the remaining ratio is at least $b$. This takes finitely many steps. Removing the entire source would force all the original maps into a target subspace of dimension at most $aS$, and is allowed, with zero remaining source dimension. In all cases we have
$$\dim W\le a\dim V,\qquad R-\dim W\ge b(S-\dim V).$$

Represent the state by its $k$ amplitude matrices $T_i$ of size $R$ by $S$. Set $X=\sum_i T_i^\dagger T_i$ and $Y=\sum_i T_i T_i^\dagger$. They have the two marginal spectra, allowing a transpose. With orthogonal projections onto the subspaces above,
$$x=\operatorname{Tr}(P_V X)\le y=\operatorname{Tr}(P_W Y)$$
because all the amplitude from $V$ lands in $W$. Explicitly, $x=\sum_i\|P_W T_i P_V\|_F^2$ and $y=\sum_i\|P_W T_i\|_F^2$.

Write $t_0=\dim V/S$ and $w_0=\dim W/R$. The dimension inequalities give $w_0\le (a/r)t_0$ and $1-w_0\ge(b/r)(1-t_0)$. In particular $t_0>w_0$. The increasing affine map $L$ taking $t_0$ to $t$ and $w_0$ to $w$ sends $[0,1]$ into itself. Indeed
$$L(0)=\frac{w t_0-t w_0}{t_0-w_0}\ge0,\qquad
1-L(1)=\frac{(1-t)(1-w_0)-(1-w)(1-t_0)}{t_0-w_0}\ge0.$$
Replacing each projection $P$ by the effect $L(0)I+(L(1)-L(0))P$ therefore gives effects of normalized traces $t,w$ and state probabilities $x'=L(x)\le y'=L(y)$.

For any effect $0\le H\le I$ of normalized trace $f$ in $(0,1)$, with state probability $l$, Jensen's inequality gives
$$|l-f|\le h_p(f)e_p.$$
In the eigenbasis of the state use weights $H_{ii}$ and $1-H_{ii}$ to average the fractional deviations in two groups. Their means are $(l-f)/f$ and $(f-l)/(1-f)$. This also proves the maximum version directly. Hence
$$t-w\le |t-x'|+|y'-w|\le [h_p(t)+h_p(w)]\max(e_p(X),e_p(Y)).$$

For quadruples group $A,BC,D$ to get dimensions $(k,k^2S,k^2R)$. This replaces $u,v$ by $k^2u,k^2v$ and preserves $t,w$. Both $BC$ and $D$ are smaller sides because $1/k\le r<1$. The same lower bound applies.

## 3. States attaining the bound

**Triple endpoints.** For $m\ge2$ build a triple $(k,z_m,z_{m-1})$ with all one-party marginals flat. Start at $(k,k,1)$ with a maximally entangled pair. Given one such triple, the first two factors carry a normalized rank-$z_{m-1}$ projection with flat marginals. Complement it in dimension $k z_m$ and normalize. The new rank is $z_{m+1}$ and both marginals remain flat. Purify and reorder to advance one step.

**Quadruple endpoints.** On dimension $k z_m$ build $k^2$ projections of rank $z_{m-1}$ summing to $(k z_{m-1}/z_m)I$. At $m=1$ use zeros, at $m=2$ use the coordinate lines. To advance from $m$ to $m+2$, concatenate orthonormal column bases of their complements as $V$. Each complement has rank $z_{m+1}$ and $VV^\dagger=\lambda I$ with $\lambda=k z_{m+1}/z_m$. Complete the rows of $V/\sqrt\lambda$ to a unitary. The added rows $U$ number $k^2 z_{m+1}-k z_m=k z_{m+2}$. In each column block $U_i^\dagger U_i=(1-1/\lambda)I$. The column projections sum to $(\lambda/(\lambda-1))I=(k z_{m+1}/z_{m+2})I$, as required.

For $m\ge2$, pair these projections with the projectors of a full orthonormal maximally entangled basis on $k\times k$, taking the sum of tensor products. One such basis has vectors $k^{-1/2}\sum_{j=0}^{k-1}\exp(2\pi i h j/k)|j,j+l\bmod k\rangle$ indexed by $h,l=0,\dots,k-1$. The sum is a projection of rank $k^2 z_{m-1}$. Normalize and purify it with a fourth party of that size. Equal ranks give flat $AB$. The scalar sum and flat single-party marginals of the basis vectors give flat $AC,BC$. The singletons are flat as well. This constructs $(k,k,k z_m,k^2 z_{m-1})$.

**Joining the endpoints.** Use $u$ blocks at $m=n$ and $v$ at $m=n+1$, with common first factor for triples or common first two factors for quadruples. Give distinct blocks mutually orthogonal subspaces on each of the last two factors. Superpose them with squared amplitudes $P/u$ and $(1-P)/v$, respectively, where
$$P=t-h_p(t)E,\qquad E=(t-w)/(h_p(t)+h_p(w)).$$
Here $P=w+h_p(w)E$. For the smaller sides in question, tracing out the other side eliminates cross terms. The common factors individually and jointly are flat. The large source side (and $AC,BC$ in the quadruple) has two groups occupying fractions $t,1-t$ and carrying mass $P,1-P$, flat within each group. The target side has corresponding fractions $w,1-w$ with the same masses. The two errors are $|P-t|/h_p(t)$ and $|P-w|/h_p(w)$, both $E$. This proves the exact theorem.

## 4. How the quarter survives and fails

Let $\Delta=\ln(b/a)$. For $p=2$ the formula reduces to
$$E_2^*=\frac{\sqrt{(r-a)(b-r)}}{r+\sqrt{ab}}.$$
Differentiating its square gives maximum at $r=\sqrt{ab}$ on the continuous interval, with height $\sinh(\Delta/4)$. The discrete values from positive integers $u,v$ are dense, so this gives a supremum even if that maximizing ratio is unavailable.

As $n$ grows for fixed $k$, $\Delta\to0$. For $k=2$, $z_n=n$ and $\Delta=-\ln(1-1/n^2)\sim n^{-2}$. For $k>2$, $z_n=(L^n-L^{-n})/(L-L^{-1})$ with $L=(k+\sqrt{k^2-4})/2$, so $\Delta$ shrinks exponentially. Thus using $n^2$ unconditionally would give zero for larger $k$.

For $t\to x$ strictly between 0 and 1,
$$\frac{t-w}{\Delta}=\frac{t(1-t)(b-a)}{r\Delta}\to x(1-x).$$
Consequently
$$\boxed{K_p(x)=\lim\frac{E_p^*}{\Delta}=
\frac12 [x(1-x)^p+(1-x)x^p]^{1/p}},\qquad
K_\infty(x)=\tfrac12\max(x,1-x).$$
For fixed multiplicities $x=u/(u+vL)$, with $L=1$ at $k=2$. Arbitrary interior limiting shares are available by approximating the required ratio with positive rational numbers. At equal limiting shares, $K_p(1/2)=1/4$ for every $p$. For finite $p$ the coefficient goes to zero at vanishing share, and for the maximum it tends to $1/2$, directly from the exact formula.

**Sharp threshold.** The bracket to power $1/p$ is a weighted power mean, increasing with $p$. With $y=x(1-x)\le1/4$, $8K_3^3=y(1-2y)\le1/8$. This proves the ceiling for $1\le p\le3$. For $x=(1+s)/2$,
$$(4K_p)^p=(1-s^2)\frac{(1+s)^{p-1}+(1-s)^{p-1}}{2}
=1+\frac{p(p-3)}2s^2+O(s^4).$$
For every finite $p>3$, sufficiently small nonzero imbalance beats the quarter. For the maximum, every imbalance beats it.

**A specific test.** At $k=2$, use $u:v=1:3$. The very same sequence of dimensions gives $K_1=3/16$, $K_2=\sqrt3/8$, and $K_\infty=3/8$. Even the best possible state for the maximum exceeds the former ceiling asymptotically. The three optima may use different weights. These constants depend on the chosen measure and scale.

## Reproduction

Run `python check_quarter.py` with NumPy. The script constructs 84 states and evaluates 420 bipartitions, checks 720 integer parametrizations and prints the approach to the limits. It checks attainment numerically. The lower bound for every state comes from the subspace proof above.

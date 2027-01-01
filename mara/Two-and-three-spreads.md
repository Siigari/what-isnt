# When all three sides have to share the error

For Lucy and Dave. Proposed proofs for independent checking. No claim of publication priority. Throughout, the spread of a density matrix is the natural logarithm of its largest eigenvalue divided by its smallest, including all dimensions. A singular marginal has infinite spread. Write $T=e^{\mathrm{spread}}$ for the ratio.

## 1. Lucy's two-side law

Take a pure state on $k\times S\times R$ with $a<R/S<b$, for consecutive ratios in the sequence
$$z_0=0,\quad z_1=1,\quad z_{j+1}=kz_j-z_{j-1},\qquad a=z_{n-1}/z_n,\quad b=z_n/z_{n+1},\quad k,n\ge2.$$
Write its amplitudes as $k$ matrices from the $S$ space to the $R$ space. Take the two subspaces of the earlier argument, of dimensions $m,l$, such that every matrix sends the first into the second, $l\le am$ and $R-l\ge b(S-m)$. For full rank marginals $0<m<S$ and $0<l<R$. Indeed $m=S$ or $l=0$ would force rank loss.

For completeness, stack the maps from an $s$-space into $k$ copies of a $q$-space with $q/s<z_n/z_{n+1}$. A common kernel gives a nonzero source subspace with zero target, and handles $n=1$. Otherwise quotient the stack's target by its image. The $k$ coordinate inclusions followed by this quotient have ratio $k-s/q<z_{n-1}/z_n$. Induction gives a nonzero subspace $W$ of the $q$-space mapping into a common subspace of dimension at most $(z_{n-2}/z_{n-1})\dim W$. Hence the preimage under the stack of $k$ copies of $W$ has dimension at least $(k-z_{n-2}/z_{n-1})\dim W=\dim W/a$. Repeat on quotient source and target spaces while their ratio is less than $b$. Each added pair has ratio at most $a$, which gives both dimension inequalities upon termination.

Let $x,y$ be the probabilities in the two subspaces, using the source marginal transposed in the amplitude convention. Then $x\le y$ because all source amplitude in the first lands in the second. Write $S_-,S_+$ and $R_-,R_+$ for the extreme eigenvalues. We have
$$mS_-\le x\le y\le lR_+,\qquad (R-l)R_-\le 1-y\le 1-x\le(S-m)S_+.$$
Multiplying gives
$$T_S T_R\ge \frac{m}{l}\frac{R-l}{S-m}\ge b/a.$$
This proves Lucy's spread sum directly. Her filtering argument also works for full rank. In that proof the averages are traces of compressions divided by the respective dimensions.

Equality forces both dimension inequalities and all mass inequalities to be equalities. In particular $x=y$ excludes amplitude from the complementary source subspace to the selected target. Each of the two sectors on each side is flat, by saturation of the extreme eigenvalue bounds. There is no claim here of unique internal amplitudes.

To attain every split, write $S=u z_n+v z_{n+1}$ and $R=u z_{n-1}+v z_n$, with $u=S z_n-R z_{n+1}$ and $v=R z_n-S z_{n-1}$. These are positive integers since $z_n^2-z_{n-1}z_{n+1}=1$. Each endpoint $(k,z_j,z_{j-1})$ has flat marginals. Start at $(k,k,1)$ with a maximally entangled pair, then complement the support projection on the first two factors, normalize, purify and reorder to advance one step. Combine $u$ first-endpoint and $v$ second-endpoint states on orthogonal sectors of both large factors, with common $k$-space. Put mass $P$ uniformly across the first group and $1-P$ across the second. Write $t=u z_n/S,\ w=u z_{n-1}/R$. For $w\le P\le t$ the spreads are
$$s_S=\ell(t)-\ell(P),\qquad s_R=\ell(P)-\ell(w),\qquad \ell(q)=\ln(q/(1-q)).$$
Their sum is $\ln(b/a)$. The $k$ marginal can stay flat. Even allowing that marginal to vary cannot reduce the other two below their sum bound.

## 2. A different family with genuine three-side sharing

Let $L$ be a positive integer, $H=L^2$, and take
$$(A,B,C)=(3L,5L,15H-2).$$
Use $a,b,c$ from now on for finite upper bounds on the three eigenvalue ratios, each at least one. Define
$$F(a,b,c)=\frac{2b}{2b+3}-\frac{1}{1+2a}-\frac{H(4-3c)}{4H+(11H-2)c}.$$

**Claim.** A pure state obeying all three caps exists exactly when $F(a,b,c)\ge0$. In particular, the minimum worst spread is $\ln t$ where $t>1$ solves
$$(28H-4)t^3+12Ht^2+(3-28H)t-12H=0.$$
Every optimal state has all three ratios equal to $t$. This is a different dimension regime from section 1. For example $5/13$ exceeds the limit $(3-\sqrt5)/2$ of the neighbor sequence for $k=3$.

### Necessity

Write $\rho=\rho_{AB}$. Finite $c$ forces rank $15H-2$, so its kernel is a two-dimensional subspace. There exist $W\subset A$, $V\subset B$ of dimensions $L,2L$ such that the kernel is orthogonal to $Z=W^\perp\otimes V$.

Here is a direct proof. Treat the two kernel vectors as coefficient matrices $M_0,M_1$ from the conjugate of $B$ to $A$. First assume their stack is injective. Each kernel has dimension at least $2L$. The two spaces $M_0(\ker M_1)$ and $M_1(\ker M_0)$ have dimensions at least $2L$ in a $3L$-space, so share an $L$-space $W$. Take the direct sum of its two inverse images under these restricted maps. This gives the conjugate of a $2L$-space $V$ sent by both matrices into $W$. The general case follows by approximation by full-column-rank stacks and compactness of fixed-rank orthogonal projections. The orthogonality conditions pass to the limit.

Let $\alpha$ and $\beta$ be the probabilities on $W$ and $V$. The ratio caps give
$$\alpha\ge\frac{1}{1+2a},\qquad \beta\le\frac{2b}{2b+3}.$$
Indeed the mean eigenvalue on a complementary subspace is bounded by the ratio cap times the mean on the chosen subspace, and conversely. Also
$$\beta-\alpha=\operatorname{Tr}(\rho P_Z)-\operatorname{Tr}(\rho P_Y),\qquad Y=W\otimes V^\perp.$$
Here $Z$ has dimension $4H$ inside the support, and $Y$ has dimension $3H$. If $\lambda$ is the least positive eigenvalue of $\rho$, the two terms give $\beta-\alpha\ge H(4-3c)\lambda$.

For $1\le c\le4/3$ one must take care with the normalization. Set $q=\operatorname{Tr}(\rho P_Z)$. Then $q\ge4H\lambda$ and $1-q\le(11H-2)c\lambda$ because $Z$ lies inside the support. Hence
$$\beta-\alpha\ge\max\{4H\lambda,\ 1-(11H-2)c\lambda\}-3Hc\lambda.$$
This maximum of an increasing (possibly constant) and a decreasing line is minimized at their intersection $\lambda=1/[4H+(11H-2)c]$. This yields the third term in $F$. For $c>4/3$ the condition $F\ge0$ holds automatically. This proves necessity.

### Sufficiency and construction

The function $F$ strictly increases in each cap and $F(1,1,1)<0$. If $F\ge0$, decrease the caps along a line toward $(1,1,1)$ until $F=0$. We now construct the exact boundary state, using these decreased caps.

Put
$$\alpha=\frac{1}{1+2a},\quad \beta=\frac{2b}{2b+3},\quad
l=\frac1{4H+(11H-2)c},\quad h=cl,\quad p=\frac{5H-\alpha/h}{2}.$$
We need $0<p<1$. At equality $\beta-\alpha\ge1/15$ implies $c\le28H/(28H-1)$. Also $1/3-2/[15(15H-2)]\le\alpha\le1/3$ since $\beta\ge2/5$ and $\beta-\alpha\le H/(15H-2)$. Thus $15H-2-1/7\le 1/h\le15H-2$ and $5H-1<\alpha/h<5H$.

Use base spaces of sizes 3 and 5 with a shared pair of $L$-dimensional auxiliary factors. Let $W$ use base row 0 and $V$ base columns 0,1, including all auxiliary labels. In $W^\perp\otimes V^\perp$ on the base labels put
$$f_0=\sqrt{2/3}|1,2\rangle+\sqrt{1/3}|2,3\rangle,\qquad
f_1=\sqrt{1/3}|1,3\rangle+\sqrt{2/3}|2,4\rangle.$$
Let $K$ be the projector onto the two orthonormal vectors
$$\left(\sqrt p\,|0,i\rangle+\sqrt{1-p}\, f_i\right)\otimes
\frac1{\sqrt L}\sum_{j=1}^L |j,j\rangle,\qquad i=0,1,$$
with factors regrouped into $A,B$. Set
$$\rho=l P_Z+h(I-K-P_Z).$$
This positive matrix has trace one and rank $15H-2$. Purifying it using $C$ gives ratio $c$ there.

The sum of the two $f_i$ projectors has reductions $I_2$ and $(2/3)I_3$ on its base rows and columns. Cross terms between $|0,i\rangle$ and $f_i$ vanish on either partial trace. The auxiliary pair has flat reductions. Thus both marginals are scalar on each of their two sectors. The $W$ probability is $h(5H-2p)=\alpha$ and the $V$ probability exceeds it by $4Hl-3Hh=\beta-\alpha$. The ratios are exactly $a,b$. This proves sufficiency.

### What this means

The symmetric cap condition $F(t,t,t)=0$ gives the stated cubic. Strict increase in every argument forces all three caps to be tight at the optimum. Requiring any one marginal to be flat strictly worsens the best worst spread. Fixing any one cap to one and setting the other two equal gives the corresponding sharp conditional bound.

For $L=1$ the cubic is $24t^3+12t^2-25t-12=0$. The table gives ratios, before taking logarithms.

| Required flat marginal | Minimum largest ratio |
|---|---:|
| None | 1.0138564513 |
| A | 1.0197885433 |
| B | 1.0205431927 |
| C | 1.0224523058 |

For large $L$, substituting $t=1+x$ gives
$$1=(80H-9)x+(96H-12)x^2+(28H-4)x^3.$$
All terms are positive. Hence $x=O(1/H)$ and $L^2\ln t\to1/80$. This limit uses this particular dimension sequence and spread convention. There is no universal division by three.

## Checking the result

Run `python check_three_spreads.py` with Python 3 and NumPy. It constructs the boundary states at the symmetric optimum and at each of the three flat-side optima for $L=1,\ldots,6$. It compares the actual marginal eigenvalue ratios to the prediction. These are tests of attainment. The dimension and eigenvalue inequalities establish the lower bounds.

For background on the separate question of perfect flatness, see Bryan, Reichstein and Van Raamsdonk, [Existence of locally maximally entangled quantum states via geometric invariant theory](https://arxiv.org/abs/1708.01645). The quantitative bounds here are supplied with proofs and no claim of priority.

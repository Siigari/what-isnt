# A grid construction with K = 36

For Lucy and Dave. Proposed proof for independent checking. No priority or optimality claim.

**Theorem.** For positive integers $b\le c$ and $36c\le bE$ with $E<c$, put
$$M=2\lceil4c/E\rceil,\qquad m=\text{the least integer at least }M\text{ congruent to }1\bmod 4.$$
There are $E$ disjoint matchings of $m\le b$ cells in a $b$ by $c$ grid. Give each matching nonnegative empty weights of sum one. They can be chosen with row sums $E/b$ and column sums $E/c$. Some cells pad the matchings with zero empty weight. No divisibility assumption enters the weighting.

If $bc-E$ is divisible by four, all remaining cells can also be partitioned into four-cell matchings. Thus the occupied weights (one minus the empty weights) sum to a multiple of four on every group. If this divisibility fails, the weighted puzzle is still solved, but a partition with every occupied total a multiple of four is arithmetically impossible by this route.

## Idea

Use $N=2c$ small blocks. Each block uses two row labels, two unit labels and two column labels. On its two-by-two grid put the two unit labels on opposite diagonals, one unit per diagonal. The four weights can adjust the two row totals and two unit totals independently while giving equal totals to the columns. We first arrange the labels so no pair of labels from distinct types occurs twice across blocks.

## 1. Two balanced lists

For $q=b$ and then $q=E$, make a list of $N$ edges on the cycle with vertices $0,\ldots,q-1$, allowing repeated edges. Let
$$\theta=N/q,\quad r_i=\lfloor i\theta+1/2\rfloor,\quad \delta_i=r_i-i\theta.$$
Use $n_i=r_{i+1}-r_i$ copies of the edge $(i,i+1)$ with cyclic endpoints. Give each copy a bias
$$x_i=-\frac{\delta_i+\delta_{i+1}}{2n_i}.$$
A copy contributes $1/2+x_i$ to its left endpoint and $1/2-x_i$ to the right endpoint. The total at vertex $i$ is
$$\frac{n_{i-1}+n_i}{2}+n_ix_i-n_{i-1}x_{i-1}=\theta.$$
Here $n_i\ge2$ and $|x_i|<1/4$. Equality in the latter bound would require two consecutive rounding errors both equal to $1/2$, impossible since this would make $\theta$ integral. A vertex occurs at most $\lceil 2\theta\rceil$ times.

Connect two list positions if their edges share a vertex. Each position conflicts with at most $\lceil3\theta\rceil-1<3\theta$ others, by telescoping the counts of three consecutive edge types and excluding itself.

## 2. A swap lemma

Two simple graphs on $n$ vertices with maximum degrees $D_1,D_2$ can be put in bijection so no edge goes to an edge if $2D_1D_2<n$. Start with any bijection $\pi$. Given a conflict $ij$, swap the image of $i$ with that of a position $x$. Exclude all $x$ for which $\pi(x)$ has a neighbor among the images of neighbors of $i$, and all $x$ with a neighbor whose image is adjacent to $\pi(i)$. Each list has size at most $D_1D_2$, and both contain $i$. Thus we can also exclude $j$ and still have a candidate. No new conflict arises (an edge $ix$ would keep its original status), and $ij$ is fixed. Repetition terminates.

Apply this to the row and unit lists. Their degrees are below $3N/b$ and $3N/E$, so twice their product is strictly below $18N^2/(bE)\le N$. Now no row-unit pair occurs in two blocks.

## 3. Put two columns on every block

Connect blocks sharing a row or a unit. The maximum degree $D$ satisfies
$$D<6c/b+6c/E\le(E+b)/6.$$
In fact $6D<2c-3$. This follows immediately if $b+E\le2c-3$. For $b=c$ the row list has degree at most 5, so $6D<30+36c/E\le30+c<2c-3$ since $c\ge37$. The only remaining case is $b=E=c-1$, which requires $c\ge38$. Both lists then have degree at most 6, so $6D\le72<2c-3$.

Make two copies of each block, adjacent to each other and to both copies of every conflicting block. This graph has $4c$ vertices and degree at most $2D+1$. The target graph consists of $c$ disjoint cliques on four positions each, one clique per column. Since $6(2D+1)<4c$, the swap lemma applies. Each block gets two distinct columns. Each column sees four blocks with disjoint row and unit labels. Thus no row-column or unit-column pair can repeat.

## 4. The four weights

For a block with ordered rows $r_0,r_1$, units $u_0,u_1$, columns $s_0,s_1$ and respective row and unit biases $x,y$, give unit $u_j$ the cell $(r_i,s_{i\mathbin{\mathrm{xor}}j})$ with empty weight
$$\boxed{\frac E N\left(\frac14+\frac{(-1)^i x+(-1)^j y}{2}\right)},\qquad i,j\in\{0,1\}.$$
All four weights lie strictly between zero and one. Each column of this block gets $E/(2N)$ and occurs in four blocks, giving $E/c$. The row and unit contributions are precisely their biased halves times $E/N$. Section 1 gives $E/b$ per row and one per unit. The pair restrictions ensure each unit is a matching and no cell is shared.

## 5. Padding and the rest of the grid

Each unit occupies at most $2\lceil2N/E\rceil=M$ cells. Thus $m\le8c/E+5\le2b/9+5<3b/8$ since $b\ge37$. Throughout padding at most $mE\le8c+5E<13c$ cells are taken. For a unit short of $m$, the available row and column labels span a rectangle of more than $25bc/64>13c$ cells. At least one cell is free. Give it empty weight zero and repeat.

For the optional last step let $J=(bc-mE)/4$. If integral then $J\ge c$. Color each remaining cell $(i,j)$ by $j-i\bmod c$. These are matchings, and empty classes bring their number to $J$. Whenever one class has more than four cells and another fewer, their union, seen as a bipartite graph of rows and columns, consists of alternating paths and cycles. A path containing one more edge of the larger color exists by counting. Swap the two colors on that path. Repeating reduces the total excess until every class has size four.

## Reproduction

Use Python 3.9 or newer, with no third-party dependencies. The script checks every weight using exact fractions. Examples:

`python grid_36.py 37 38 37`

`python grid_36.py 40 40 36 --full`

`python grid_36.py 41 71 63 --full --dump`

The last option prints zero-based cells and empty weights. The full option also constructs every leftover four. The algorithm is deterministic and intended as a reference implementation. The proof alone handles all sizes in the theorem.

The factor 36 is sufficient. At $b\le36$ its range is empty, so this does not subsume the small examples close to the counting limit.

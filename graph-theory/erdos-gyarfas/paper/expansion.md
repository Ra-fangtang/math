# Exact cycle lengths from expansion and disjoint triangles

All graphs here are finite, simple and undirected. For a graph $H$, write $\partial_H S$ for the edges with precisely one end in $S$. Say that $H$ has edge expansion at least $\alpha$ if $|\partial_H S|\ge\alpha |S|$ whenever $|S|\le |V(H)|/2$.

**Theorem.** Let $H$ have $n\ge2$ vertices, maximum degree $\Delta$, and edge expansion at least $\alpha>0$. Replace each vertex by a disjoint triangle and represent each edge by one edge between the corresponding triangles, choosing a corner at each end. For every edge require that at least one of its two chosen corners carries no other intertriangle edge. Extra edges in an ambient graph may be ignored. Put
\[
 \rho=\alpha/\Delta,\qquad
 D=2\left\lceil\frac{\log n}{\log(1+\rho/8)}\right\rceil,\qquad
 t=\left\lfloor\rho n/32\right\rfloor .
\]
Then the replacement graph contains a simple cycle of **every integer length**
\[
                       24D+12\ \le q\le\ 4t/3.
\]
In particular, $t\ge36D+18$ suffices for a power of two. Indeed the smallest power at least $24D+12$ is less than $2(24D+12)$.

The attachment condition permits two or more edges to use the same corner as long as their opposite ends are individually unshared. The proof also applies under a weaker assumption. On every simple cycle of $H$, at least half the vertices have distinct entry and exit corners.

**Context.** [Friedman and Krivelevich](https://arxiv.org/abs/1912.11011) give an approximate cycle-length theorem in expanders. [MathLab, Cor. 4.2 and Thm. 4.4](https://hexagonmath.org/pdf/2612.01080v1) establish disjointness under minimality assumptions and the exact lift-length interval $[r+a, r+2a]$ for a fixed cycle with $a$ active vertices in the triangle contraction model. The new contribution below is the adaptive stopping rule driven purely by edge expansion that finds a base cycle whose lift interval contains any prescribed integer $q \in [24D+12, 4t/3]$. The argument below is self-contained. No priority claim is made.

## Small checks before the proof

The accompanying Python check built 75,762 explicit simple lifts, one per attainable length for all 8,184 orientations of rings of lengths 3 through 12. Each edge goes from an unshared corner to the designated incoming corner at its other end. This realizes all possible patterns of shared incoming corners needed for the application below.

The second check tested path growth and closure on the Petersen graph, $K_{3,3}$, the hexagonal prism, $GP(7,2)$ and the Heawood graph, for each choice of starting vertex. It checked 296 simple closures in total. These tiny graphs have $t=0$. For this stress test the program substituted budgets $b=1,2,3$ and used $\Delta b$ in place of $\alpha n/32$ in the prefix test. In 34 of the 168 trials the remaining graph reached half the order or less and the trial stopped. The proof below gives a guarantee only with its own numerical hypotheses.

## Proof

Fix a target integer $q$ in the stated interval. In particular $t\ge1$, $\Delta\le\alpha n/32$ and $n\ge32$, since testing a singleton gives $\rho\le1$. Put $\beta=\alpha/8$ and $K=\alpha n/32$.

### 1. A connected set that stays accessible

In any graph of order at most $n$, maximum degree at most $\Delta$ and expansion at least $\beta$, every ball of size at most half the order grows by a factor of at least $1+\beta/\Delta$ in one more step. Its boundary edges meet at least $\beta$ times its size divided by $\Delta$ new vertices. Consequently every ball of radius $D/2$ has more than half the vertices, since otherwise its size by then would be at least $n$. Two such balls meet, giving diameter at most $D$.

Order $V(H)$ by breadth-first search from a fixed root. Include the empty prefix. Call a prefix $P$ admissible if there exists $U\supseteq P$ satisfying all three conditions
\[
 |U|\le n/2,\qquad E_H(P,V(H)\setminus U)=\varnothing,\qquad
 |\partial_H U|\le\beta |U|+K.
\]
Take the last admissible prefix $P$ and a witnessing $U$. These exist because the empty prefix works with $U=\varnothing$. The full prefix fails. Expansion gives
\[
 |U|\le K/(\alpha-\beta)=n/28.
\]
Let $R=P\cup\{x\}$ be the next prefix. Its size is less than $n/2$, so all its vertices are in the root's ball of radius $D/2$ by the ball estimate for $H$. Every shortest path from a prefix vertex back to the root stays in the prefix, as distances strictly decrease. Thus $H[R]$ is connected of diameter at most $D$.

Begin by removing $R$. Allow up to $t$ individual deletions, interspersed with the following pruning operation. In the current remaining graph delete a nonempty set $S$ of at most half its vertices if its current boundary has size less than $\beta|S|$. Prune until this is impossible before each individual deletion and again after the last deletion.

Write $B$ for the union of pruned sets, $T$ for the individually deleted vertices, and $W=R\cup B\cup T$. Each pruned set has at most its original pruning boundary going into the current complement of $W$. Summing gives at most $\beta |B|$ edges from $B$ to that complement.

**The remaining graph always has more than $n/2$ vertices.** Suppose that $|W|$ first reaches $n/2$ or more. Just before the step $|W|<n/2$, and the step removed at most half the remaining graph, so now $|W|\le3n/4$. Thus $Z=U\cup W$ satisfies
\[
 n/2\le |Z|\le n/28+3n/4=11n/14.
\]
Its boundary has size at least $3\alpha n/14$ by expansion of the complement. On the other hand, $R\subseteq U\cup\{x\}$ gives
\[
 \begin{aligned}
 |\partial_H Z|&\le |\partial_H U|+\Delta+\Delta|T|+\beta|B|\\
 &\le \alpha n\left[\tfrac18(\tfrac1{28}+\tfrac34)+\tfrac3{32}\right]
 <3\alpha n/14.
 \end{aligned}
\]
Here $\Delta|T|\le\Delta t\le K$ and $\Delta\le K$. This contradiction proves the claim.

There is always an edge from $R$ to the remaining graph. Otherwise $W$ witnesses admissibility of $R$, since $|W|<n/2$ and $|\partial_H W|\le\beta |B|+\Delta|T|\le\beta |W|+K$. This contradicts the choice of $P$. After each full pruning the remaining induced graph has expansion at least $\beta$ by construction, hence diameter at most $D$.

### 2. A growing path with a short return

Call the remaining vertex set after full pruning $A$. Start a path $L$ with an edge from $R$ to $A$. Maintain the property that only its first vertex belongs to $R$ and only its last vertex belongs to $A$.

For a step, individually delete the last vertex $v$ and prune to obtain a smaller set $A'$. In $H[A]$, before the deletion, choose a shortest path from $v$ to $A'$. Its length lies between one and $D$. Its interior misses $A'$ by shortestness. Since $L$ met $A$ only at $v$, appending this path preserves simplicity and the required property with $A'$ in place of $A$. We can make $t$ steps.

At any stage with at least two path edges, close $L$ by taking an edge from $A$ to $R$ together with shortest paths inside $H[A]$ and $H[R]$ to the respective ends of $L$. This adds at most $2D+1$ edges. Either shortest path can have length zero. The closing path and $L$ have disjoint interiors, and their endpoints are distinct. The edge from $A$ to $R$ cannot belong to $L$ because $L$ has at least two edges and meets each set only at one end. Hence the result is a simple cycle.

### 3. Choosing the length

A cycle vertex or an internal path vertex is active if the two incident edges used there attach to different corners. On an $r$-cycle the number $a$ of active vertices is at least $r/2$. Indeed, two consecutive inactive vertices would use an edge with both corners shared. Pair each inactive vertex with its active successor.

A cycle lifts to every length from $r+a$ to $r+2a$ (cf. [MathLab, Thm. 4.4](https://hexagonmath.org/pdf/2612.01080v1)). At active vertices use the edge between the corners or the two-edge route through the third corner. At inactive vertices use just the common corner. The choices are independent and yield simple cycles because the base cycle visits each triangle once and the triangles are disjoint. Moreover $r+2a\ge 4(r+a)/3$ by $2a\ge r$.

For the growing path let $F(L)$ be its number of edges plus its number of active internal vertices. It starts at one and increases by at least one and at most $2D$ in each step. In fact appending $d$ edges makes $d$ more vertices internal and leaves every old internal transition unchanged. Stop the first time $F(L)\ge3q/4$. This happens by step $t$ because $3q/4\le t$. At least one step has occurred. Closing now adds at most $2D+1$ edges and at most $2D+2$ new transitions. The resulting cycle satisfies
\[
 3q/4\le r+a <3q/4+2D+(2D+1)+(2D+2)
                       =3q/4+6D+3\le q.
\]
Its largest lift has length at least $4(r+a)/3\ge q$. The interval of simple lifts therefore includes $q$. This proves the theorem.

## A separator consequence for triangle centres

Suppose a graph $G$ has no power-of-two cycle and contains disjoint triangles of the following form. Each has a degree-four centre and two degree-three vertices, and every edge between these triangles joins a degree-three vertex to a centre. For an illustrative family (without invoking global minimality as in [MathLab, Cor. 4.2](https://hexagonmath.org/pdf/2612.01080v1)): suppose the vertices of degree at least four form an independent set, and select two-vertex components of the subgraph induced by degree-three vertices, each with a chosen common neighbour of degree four, **so that the chosen neighbours are pairwise distinct**. Each component and its chosen neighbour form a triangle; the triangles are pairwise disjoint, and each edge between them joins a degree-three vertex to the centre of another triangle.

Form $H$ with one vertex per triangle and one edge per edge between different triangles. Each such edge has an unshared corner at its degree-three end. Two edges between the same pair of triangles would give two distinct common neighbours of their centres in $G$, hence a 4-cycle. Thus $H$ is simple and has maximum degree at most four.

For every subgraph $J$ of $H$ of order $m\ge2$, some nonempty $S$ of size at most $m/2$ satisfies
\[
              |\partial_J S|\le 4 |S| \sqrt{42000\log(m)/m}.
\]
For disconnected $J$ take a smallest component. Otherwise use its actual edge expansion $\alpha$ (the minimum boundary ratio) and maximum degree $\Delta$. The theorem applied to $J$ forces $t<36D+18$. Since $\log(1+\rho/8)\ge \rho/16$ by integrating $1/(1+x)\ge1/2$ on $[0,\rho/8]$, we get
\[
 \rho m/32<36D+19\le1152(\log m)/\rho+91.
\]
Multiplication by $32\rho$, followed by $\rho\le1$ and $\log m\ge\log 2$, gives $\rho^2 m<42000\log m$. Taking a set minimizing the boundary ratio proves the claim.

In particular every such $J$ has a cut into two parts of sizes between $m/3$ and $2m/3$ with at most $4\sqrt{63000m\log m}$ crossing edges. Repeatedly take the indicated small set in the remaining induced graph until at least $m/3$ vertices have been removed. Each step starts with more than $2m/3$ remaining, and removing at most half leaves more than $m/3$. The boundary cost per removed vertex is at most $4\sqrt{63000\log(m)/m}$ at every step. Sum over at most $m$ removed vertices, counting all final crossing edges at least once.

**Referee check.** The delicate point is preserving an edge back to $R$ after adaptive deletions. A fixed set chosen solely for its small diameter could be separated by the pruning. The last-admissible-prefix argument uses the old witness $U$ only to control the first possible crossing of half the order. It starts the actual deletions from $R$, so the budget $K$ is still fully available in the later admissibility contradiction. The separator applies to the triangle graph and its subgraphs. It gives no expansion obstruction for arbitrary cubic graphs lacking such triangles.

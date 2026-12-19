# Sharp Power-of-Two Cycle Bounds for the Erdős–Gyárfás Conjecture at Treewidth at Most Four, Abelian Lifts, and Triangle-Replaced Expanders

*GitHub-readable edition of [main.tex](main.tex) · December 2026*  
*MSC 2020: 05C38, 05C83, 05C75, 05C48*

---

## Abstract

The Erdős–Gyárfás conjecture asserts that every nonempty finite simple undirected graph with minimum degree at least $3$ contains a simple cycle whose length is a power of two. We determine sharp upper bounds on the shortest power-of-two cycle length for graphs of small treewidth, imposing no restrictions on planarity, regularity, girth, connectivity, or order.

1. Every nonempty finite simple graph $G$ satisfying $\delta(G)\ge 3$ and $\operatorname{tw}(G)\le 3$ contains $C_4$, $C_8$, or $C_{16}$. More precisely, every boundary-partitioned width-$3$ piece avoiding $C_4, C_8, C_{16}$ has exactly $3$ terminals, at most $15$ interior vertices, and is terminal-preserving isomorphic to a **unique** graph in an explicit catalogue of $18$ pairwise non-isomorphic graphs. The bound $16$ is attained by a connected cubic graph on $60$ vertices of treewidth $3$.
2. Every nonempty finite simple graph $G$ satisfying $\delta(G)\ge 3$ and $\operatorname{tw}(G)\le 4$ contains $C_4$, $C_8$, $C_{16}$, or $C_{32}$, proved via a finite closure enumeration of $2{,}460$ admissible boundary pieces ($30$ with $3$ terminals and interior order at most $15$; $2{,}430$ with $4$ terminals and interior order at most $30$; none with fewer than $3$ terminals). The bound $32$ is attained by a connected cubic graph on $122$ vertices of exact treewidth $4$. Consequently, every counterexample to the unrestricted Erdős–Gyárfás conjecture has $\operatorname{tw}(G)\ge 5$, and every component obtained by deleting a cut vertex (together with that cut vertex) also has treewidth at least $5$.
3. We establish two complementary structural results:
   - For any $L=2^r$ ($r\ge 2$) and any nonempty finite simple $L$-regular graph $Q$, every abelian lift of the cubic $L$-cycle replacement of $Q$ contains a simple cycle of length $L$, $4L$, or $8L$, and the bound $8L$ is sharp for every $L$ even among connected finite cyclic lifts.
   - Replacing each vertex of an $\alpha$-edge-expanding graph $H$ (maximum degree $\Delta$, order $n$) by a disjoint triangle under an unshared-corner attachment condition produces a simple cycle of every integer length in $[24D+12,\,4t/3]$, yielding a sublinear balanced separator for pairwise-disjoint triangle-centre quotients.

Both global bounds are formalized in Lean 4 with Mathlib. The $38$ modules in [the kernel suite](../lean4/kernel/README.md) verify the width-$3$ bound, unique $18$-type classification, the two sharpness examples and the abelian-lift upper bound using only standard axioms. For width $4$, [the soundness proof](../lean4/reflection/EgLean/Treewidth4Sound.lean) reduces the global bound to a Boolean check on $2{,}460$ pieces. The [concrete evaluation](../lean4/reflection/EgLeanTw4/Check.lean) uses one `native_decide`. Independent C++17 code covers all $27{,}462{,}421{,}980$ unordered pairs of labelled placements with repetition and matches all $497{,}813$ legal outputs to the table.

---

## 1. Introduction

In 1995, Erdős and Gyárfás conjectured that every nonempty finite simple undirected graph $G$ with $\delta(G)\ge 3$ contains a simple cycle of length $2^k$ for some integer $k\ge 2$ (allowing chords). Recent work by Ducoffe and Dumitru [DD26] proves that more than $2/3$ of the vertices of any minimal counterexample have degree $3$, verifies the conjecture through orders $40$ (general), $48$ (cubic), and $66$ (bipartite) (cf. also [Tr26]), and identifies bounded treewidth as a natural direction. Independently, MathLab [ML26, Theorem 3.1] proves that $\delta(G)\ge 3$ and pathwidth $\operatorname{pw}(G)\le 3$ force $C_4$ or $C_8$, noting that branching bags in general tree decompositions pose an additional difficulty. The induced-path results include $P_{10}$-free graphs [HS23] and $P_{13}$-free graphs [HSS24].

Since every finite simple graph with $\operatorname{tw}(G)\le 2$ satisfies $\delta(G)\le 2$, the case $\operatorname{tw}(G)\le 3$ is the first nontrivial treewidth regime. Let $d_{\mathrm{dyad}}(G)\in\{4,8,16,\ldots\}\cup\{\infty\}$ denote the shortest length of a simple power-of-two cycle in $G$.

**Theorem 1.1 (Sharp power-of-two cycle bounds at treewidth 3 and 4).**
For nonempty finite simple undirected graphs $G$:
$$\max\{\,d_{\mathrm{dyad}}(G) : \delta(G)\ge 3,\ \operatorname{tw}(G)\le 3\,\} = 16,$$
$$\max\{\,d_{\mathrm{dyad}}(G) : \delta(G)\ge 3,\ \operatorname{tw}(G)\le 4\,\} = 32.$$
Both maxima are attained by connected cubic graphs (orders $60$ and $122$, exact treewidths $3$ and $4$). Consequently, every counterexample to the unrestricted Erdős–Gyárfás conjecture satisfies $\operatorname{tw}(G)\ge 5$.

| Result | Scope | Primary Proof | Independent Verification |
| :--- | :--- | :--- | :--- |
| **Theorem 1.1** ($\operatorname{tw}\le 3$) | $\delta\ge 3,\ \operatorname{tw}\le 3 \Rightarrow d_{\mathrm{dyad}}\le 16$ | Hand proof (§3) | Lean 4 kernel (`erdos_gyarfas_tw3`) |
| **Theorem 1.2** | Unique $18$-type `≃g` classification | Hand proof + $(\lvert I\rvert, W_5)$ | Lean 4 kernel (`classification_unique`) |
| **Sharpness** ($\operatorname{tw}=3$) | $60$-v. cubic, $\operatorname{tw}=3$, no $C_4,C_8$, has $C_{16}$ | Explicit order (§3.4) | Lean 4 kernel (`sharp3_verified` for $\operatorname{tw}\le3$) and the degree lower bound |
| **Theorem 1.1** ($\operatorname{tw}\le 4$) | $\delta\ge 3,\ \operatorname{tw}\le 4 \Rightarrow d_{\mathrm{dyad}}\le 32$ | Closure ($2{,}460$ types, §4) | [Lean 4 reflection](../lean4/reflection/EgLean.lean) (`erdos_gyarfas_tw4`) and independent C++17 |
| **Sharpness** ($\operatorname{tw}=4$) | $122$-v. cubic, $\operatorname{tw}=4$, no $C_4,C_8,C_{16}$, has $C_{32}$ | Explicit order (§4.3) | Lean 4 kernel (`sharp4_verified`) |
| **Theorem 1.3** | Abelian lift $\Rightarrow L,4L,8L$ (sharp) | Collision + cyclic lift (§5) | Lean 4 (upper bound) + Python audit |
| **Theorem 1.4** | Expander $\Delta$-repl. $\Rightarrow [24D+12,4t/3]$ | Adaptive pruning (§6) | Hand proof + Python audit |

---

## 2. Preliminaries and the Treewidth-to-Closure Reduction

**Definition 2.1 (Tree decomposition).** A *tree decomposition* of $G=(V,E)$ is a finite tree $T$ with bags $(B_t)_{t\in V(T)}$, $B_t\subseteq V$, such that: (i) every vertex lies in some bag, (ii) every edge has both endpoints in some bag, and (iii) for every $v\in V$, the occurrence set $T_v=\{t\in V(T):v\in B_t\}$ induces a connected subtree of $T$. Its *width* is $\max_t|B_t|-1$.

**Definition 2.2 (Width-$k$ boundary problem).** Let $G=(V,E)$ be a finite simple graph whose vertex set is explicitly partitioned as $V = I \sqcup P$ ($I\cap P=\varnothing$, $I\cup P=V$). Then $(G,I,P)$ is a *width-$k$ boundary problem* if: (i) $I\neq\varnothing$ and $G[I]$ is connected; (ii) $\deg_G(v)\ge 3$ for every $v\in I$; (iii) $P$ is independent and every $p\in P$ has a neighbor in $I$; and (iv) $G$ has a tree decomposition of width at most $k$ with a bag $B_r\supseteq P$.

Root such a decomposition at $r$, let $t(v)$ be the unique shallowest node of $T_v$, and process $I$ in nonincreasing order of $\operatorname{depth}(t(v))$ (breaking ties arbitrarily), leaving $P$ unprocessed. For each connected component $C$ of processed vertices, let $D=N_G(C)\setminus C$ and let the *recorded piece* $G_C$ on $C\cup D$ retain precisely the edges incident with $C$.

**Lemma 2.3 (Boundary bound).** When $x\in I$ is processed and forms a new connected component $C$ with boundary $D=N_G(C)\setminus C$, we have $D\cup\{x\}\subseteq B_{t(x)}$, and hence $|D|\le k$.

*Proof.* The union $T_C=\bigcup_{v\in C}T_v$ is a connected subtree of $T$, so it has a unique shallowest node $t^*$. Pick $v\in C$ with $t^*\in T_v$. Since $v$ was processed no later than $x$, $\operatorname{depth}(t(x))\le\operatorname{depth}(t(v))\le\operatorname{depth}(t^*)\le\operatorname{depth}(t(x))$, forcing $t^*=t(x)$. For any $w\in D$, an edge $uw$ ($u\in C$) gives a bag $z\in T_u\cap T_w\subseteq T_C\cap T_w$. Both $t(x)$ and $t(w)$ are ancestors of $z$, and since $w$ is unprocessed (including $w\in P$, where $\operatorname{depth}(t(w))=0$), $\operatorname{depth}(t(w))\le\operatorname{depth}(t(x))$. Hence $t(x)$ lies on the tree path from $t(w)$ to $z$; by connectedness of $T_w$, $t(x)\in T_w$, i.e. $w\in B_{t(x)}$. Thus $|D|\le |B_{t(x)}|-1\le k$. $\square$

**Lemma 2.4 (Exhaustive gluing rule).** Under the width-$k$ gluing operation on slots $\{0,1,\ldots,k\}$ (injecting terminals of any finite multiset of prior pieces so each image contains slot $0$, keeping interiors disjoint, adding any subset of edges from $0$ to $\{1,\ldots,k\}$ with $\deg(0)\ge 3$, rejecting forbidden simple cycles in $\mathcal{L}$, dropping isolated positive slots, moving $0$ into the interior):
1. Every recorded piece of a width-$k$ boundary problem avoiding $\mathcal{L}$ lies in any set $\mathcal{F}$ closed under this rule.
2. Every generated piece satisfies Definition 2.2 and avoids $\mathcal{L}$.
3. If every piece in $\mathcal{F}$ has at least $3$ terminals, then every nonempty finite simple graph $G$ with $\delta(G)\ge 3$ and $\operatorname{tw}(G)\le k$ contains a simple cycle of some length in $\mathcal{L}$.

*Proof.* Every edge incident with a previously processed vertex is already in its child, distinct preceding components have disjoint interiors with no edges between them, and no child contains terminal-terminal edges; thus the newly added edges at $x$ are precisely the edges from $x$ to $D$, with $|D|\le k$ by Lemma 2.3. Taking any connected component of $G$ with $P=\varnothing$ would otherwise produce a $0$-terminal piece in $\mathcal{F}$, a contradiction. $\square$

---

## 3. Complete Hand Proof and Unique 18-Type Classification at Treewidth Three

Fix $k=3$ and $\mathcal{L}=\{4,8,16\}$.

### 3.1 The 18 Standard Pieces

Define six seed graphs:
- **Elementary pieces:** $S$ (star $K_{1,3}$, $|I|=1$); $T$ (triangle $uvh$ with pendant leaves at $u,v$, terminals $h$ and the two leaves, $|I|=2$); $U$ (triangle with pendant leaf at each vertex, $|I|=3$).
- **Large seed pieces** (initially having three degree-$2$ terminals):
  - $X$: triangle $t_1t_2t_3$, hub $s$, terminals $p_1,p_2,p_3$ with edges $p_it_i, p_is$ (unextended $X$ has disconnected interior and serves only as the temporary union $S\cup U$).
  - $Y$: two disjoint triangles $AA'q$ and $BB'r$ with edges $pA, pB, A'B'$; terminals $p,q,r$ (tips $q,r$).
  - $Z$: two disjoint copies $Y_1, Y_2$ of $Y$ joined by edge $q_1q_2$ and two-edge path $r_1zr_2$; terminals $p_1,p_2,z$.

> *Prior attribution:* $Y$ and $Z$ are isomorphic to Exoo's $H_7$ and $H_{15}$ [Ex14]; Garcia [Ga26, §3] also records their unrestricted terminal path spectra. New here are the third-terminal-avoiding path guarantees, the complete width-$3$ closure and unique $18$-type isomorphism classification, and the sharp width-$3$ assembly.

Allowing each degree-$2$ terminal of $X,Y,Z$ to be extended at most once by attaching a single pendant leaf (excluding unextended $X$) gives $3 + 3 + 6 + 6 = 18$ standard graphs $F_1,\ldots,F_{18}$.

### 3.2 Guaranteed Path-Length Table

Let $t\in\{0,1,2\}$ be the number of extended endpoints in the selected terminal pair.

| Piece and terminal pair | Guaranteed lengths | Avoiding the third terminal |
| :--- | :--- | :--- |
| $S$, any pair | $\{2\}$ | $\{2\}$ |
| $T$, pair containing $h$ | $\{2,3\}$ | $\{2,3\}$ |
| $T$, the two leaves | $\{3,4\}$ | $\{3\}$ |
| $U$, any pair | $\{3,4\}$ | $\{3,4\}$ |
| $X$, any pair | $[2+t,\,6+t]$ | $[2+t,\,4+t]$ |
| $Y$, pair containing $p$ | $[2+t,\,6+t]$ | $[2+t,\,5+t]$ |
| $Y$, the two tips $q,r$ | $[3+t,\,6+t]$ | $[3+t,\,5+t]$ |
| $Z$, any pair | $[7,\,14]$ | $[7,\,13]$ |

*Direct check:* For $X$: $p_isp_j$ (2), $p_it_it_jp_j$ (3), $p_it_it_kt_jp_j$ (4) avoid $p_k$; $p_isp_kt_kt_jp_j$ (5) and $p_isp_kt_kt_it_jp_j$ (6) use $p_k$. For $Y$: $pAq, pAA'q, pBB'A'q, pBB'A'Aq, pBrB'A'Aq$ give $2\dots 6$ (only length $6$ uses $r$); $qA'B'r, qAA'B'r, qAA'B'Br$ give $3\dots 5$ avoiding $p$ and $qA'ApBB'r$ gives $6$. For $Z$: $r_1,r_2$ are interior, so $p_1$ to $p_2$ via $q_1q_2$ gives $[2,6]+1+[2,6]=[5,13]$ avoiding $z$ and via $r_1zr_2$ gives $[6,14]$; $p_1$ to $z$ gives $[3,7]$ inside $Y_1$ and $[2,6]+1+[3,6]+1=[7,14]$ (or $[7,13]$ avoiding $p_2$) via $q_1q_2$. Shifting by $t\in\{0,1,2\}$ preserves $[7,14]$ and $[7,13]$. Every row other than $S$ contains $3$ or $7$, so no direct terminal-terminal edge can be added to $T,U,X,Y,Z$ without forming $C_4$ or $C_8$.

### 3.3 Closure and Exact Unique 18-Type Classification

**Theorem 1.2 (Exact unique 18-type classification at width 3).** Every width-$3$ boundary problem $(G,I,P)$ avoiding $C_4,C_8,C_{16}$ satisfies $|P|=3$, $|I|\le 15$, and has a **unique** $k\in\{1,\ldots,18\}$ with a graph isomorphism $\varphi:G\xrightarrow{\sim} F_k$ satisfying $\varphi(P)=P(F_k)$ and $\varphi(I)=I(F_k)$.

*Proof sketch (full details in [main.tex](main.tex) §3 and formally verified in [Classification.lean](../lean4/kernel/Classification.lean) and [IsoUnique.lean](../lean4/kernel/IsoUnique.lean)):*
- **Equal supports $\{x,a,b\}$:** $S+S, S+T, T+T$ give $2+2=4$; $T+U, U+U$ give $4+4=8$ (avoiding the third); only $S+U$ survives, forming temporary unextended $X$. Any elementary piece with a large piece gives $2+6, 2+14, 3+5,$ or $3+13$. Among three pairs of a support, $X$ and $Y$ each have at most one pair missing clean length $4$ (the doubly extended tips of $Y$), so two pieces of types $X,Y$ give $4+4=8$; $Z$ with $X,Y$ gives $12+4=16$; $Z+Z$ gives $8+8=16$.
- **Distinct supports:** Large + elementary fails as above; two large involving $Z$ give $8+8$ or $11+5$. For two of $X,Y$, the only pair avoiding $4+4$, $5+3$, and $8+8$ is $[5,8]$ paired with $[4,7]$—forcing two copies of $Y$ sharing their tips (one doubly extended, one singly extended), so three large children are impossible. For three elementary children on $xab,xbc,xca$, call a pair *strong* if it has length $2$ and *weak* otherwise (then length $4$). Opposite types on each of $xa,xb,xc$ force strong-count vector $(1,1,1)$ or $(2,1,0)$, and in every case the three paths excluding $x$ avoid $x$ and sum to $2+3+3=8$, forming a simple $C_8$.
- **Finishing $0,1,2$ children:** $0$ children gives $S$; $1$ child gives $T$ (from $S$), $U$ (from $T$ at $h$), or single-terminal extensions of $X,Y,Z$ (including the first extension of temporary $X$); $2$ elementary children give $Y_{000},Y_{010},Y_{011}$; $2$ copies of $Y$ sharing tips give $Z_{000},Z_{010},Z_{011}$. In every surviving case $|P|=3$, proving the width-$3$ part of Theorem 1.1.
- **Uniqueness via $(|I|, W_5)$:** Defining $W_5(G,P) = \mathbf{1}_P^{\mathsf T} A^5 \mathbf{1}_P$ (directed length-$5$ walks from $P$ to $P$) yields $18$ pairwise distinct pairs $(|I|, W_5)$:

| Type | $\lvert I\rvert$ | $W_5$ | Type | $\lvert I\rvert$ | $W_5$ | Type | $\lvert I\rvert$ | $W_5$ |
| :--- | ---: | ---: | :--- | ---: | ---: | :--- | ---: | ---: |
| $S$ | 1 | 0 | $Y_{000}$ | 4 | 94 | $Z_{000}$ | 12 | 50 |
| $T$ | 2 | 56 | $Y_{010}$ | 5 | 62 | $Z_{010}$ | 13 | 28 |
| $U$ | 3 | 36 | $Y_{011}$ | 6 | 40 | $Z_{011}$ | 14 | 8 |
| $X_{100}$ | 5 | 58 | $Y_{100}$ | 5 | 76 | $Z_{100}$ | 13 | 18 |
| $X_{110}$ | 6 | 36 | $Y_{110}$ | 6 | 38 | $Z_{110}$ | 14 | 10 |
| $X_{111}$ | 7 | 6 | $Y_{111}$ | 7 | 10 | $Z_{111}$ | 15 | 4 |

### 3.4 Sharpness at Treewidth 3 (Order 60)

Connect four disjoint copies of unextended $Z$ (copies $0,1,2,3$, $60$ vertices, $90$ edges) by matching $(p_1,p_1)$ and $(p_2,p_2)$ within pairs $(0,1)$ and $(2,3)$, and linking $(z,z)$ for $(1,2)$ and $(3,0)$ (`../computation/sharp3.edges`). Eliminating each $Z$-interior and then the matched $p_1,p_2$ vertices leaves the four $z$-vertices with filled degree at most $3$ throughout ($\operatorname{tw}=3$). Any cycle leaving a copy uses exactly $2$ of its $3$ external edges, costing $\ge 2+2\cdot 5=12$ across a matched pair or $\ge 4+4\cdot 3=16$ around all four copies; thus $C_4$ and $C_8$ are absent and $C_{16}$ is attained.

---

## 4. Computer-Assisted Sharp Bound 32 at Treewidth Four

At $k=4$ and $\mathcal{L}=\{4,8,16,32\}$, the gluing closure (`../computation/closure.py`) terminates on exactly **$2{,}460$** types: $30$ with $3$ terminals ($|I|\le 15$) and $2{,}430$ with $4$ terminals ($|I|\le 30$), with $0$ pieces having fewer than $3$ terminals (byte-identical `../computation/types4.json`, SHA-256 `bcc2466d...15225a43`).

To check the closure with a separate implementation, an independent clean-room `C++17` verifier (`../referee/verifier.cpp`, zero shared code) enumerated all $N = 30\cdot 36 + 2430\cdot 96 = 234{,}360$ labelled placements and all $N(N+1)/2 = 27{,}462{,}421{,}980$ unordered pairs without first-child slot normalization:

| Quantity (`../referee/replay4-all.txt`) | Exact count |
| :--- | ---: |
| Candidate unordered pairs of labelled placements | 27,462,421,980 |
| Pairs rejected by two clean terminal-avoiding paths | 27,459,084,912 |
| Pairs examined directly | 3,337,068 |
| Union rejections at $C_8$ / $C_{16}$ / $C_{32}$-only | 1,855,536 / 2,989,920 / 83,268 |
| Edge subsets at slot $0$ satisfying $\deg(0)\ge 3$ | 13,848,665 |
| Finishing rejections at $C_4$ / $C_8$ / $C_{16}$ | 2,767,764 / 8,129,544 / 2,453,544 |
| Legal outputs / distinct matched types / missing types | **497,813 / 2,460 / 0** |

**Theorem 4.1 (Sparse-cut & cut-vertex obstruction).** In any graph $G$ with $\delta(G)\ge 3$ avoiding $C_4,C_8,C_{16},C_{32}$, for any nonempty connected $I$ with $P=N_G(I)\setminus I$, if the recorded graph on $I\cup P$ has a width-$4$ tree decomposition with a bag containing $P$, then $|P|\in\{3,4\}$ ($|I|\le 15$ for $|P|=3$; $|I|\le 30$ for $|P|=4$). In particular, for any cut vertex $v$ of a connected counterexample, every component of $G-v$ together with $v$ has treewidth at least $5$.

**Sharpness at treewidth 4 (order 122).** Two disjoint $61$-vertex $K_{2,3}$-quotient halves built from eight copies of $H_{15}$ and two singletons, linked by a $3$-edge matching between ports at pairwise distances $8,11,8$ (`../computation/sharp4.edges`), form a connected cubic graph $G_{122}$ with descending elimination width $4$, no $C_4,C_8,C_{16}$, an explicit $C_{32}$, and exact treewidth $\operatorname{tw}(G_{122})=4$ (certified both via Theorem 1.1 in [Sharp4.lean](../lean4/kernel/Sharp4.lean) and via an independent $12$-vertex minimum-degree-$4$ minor in `../referee/sharp4-certificate.json`).

---

## 5. Sharp Power-of-Two Bounds for Abelian Lifts

**Theorem 1.3.** Fix $L=2^r$ ($r\ge 2$), let $Q$ be any nonempty finite simple $L$-regular graph, and let $X$ be the cubic $L$-cycle replacement of $Q$. Every lift of $X$ by an abelian group $H$ contains a simple cycle of length $L$, $4L$, or $8L$. Moreover, $8L$ is sharp for every $L$ even for connected finite cyclic lifts. For every such $L$ there exists a connected finite cyclic lift whose simple cycle spectrum through $6L$ is exactly $\{4L+4\}\cup\{4L+4d : 3\le d\le L/2\}$.

*Proof summary (complete proof in [main.tex](main.tex) §5):*
- **Upper bound (verified in Lean 4 for arbitrary `AddCommGroup H`):** Taking two vertices at distance $2$ on a ring $R_i$ and the complementary arc of length $L-2$ plus their two links yields a dumbbell of two disjoint $L$-cycles $A,B$ joined by a length-$L$ path $D$ ($M=4L, 2M=8L$). Separating ring voltages $u,v\in H$ into (1) $u=0$ or $v=0$ (length $L$), (2) $u=\pm v\neq 0$ (walk $ADBD^{-1}$, length $4L$), and (3) $u,v\neq 0, u\neq\pm v$ (commutator walk $ADBD^{-1}A^{-1}DB^{-1}D^{-1}$, length $8L$, four distinct connector sheets $0,u,u+v,v$) guarantees a simple lifted cycle in every case (closing the collision gap in an unqualified reading of [KW08, Prop. 4.4]).
- **Sharpness:** Build a finite connected simple $L$-regular Cayley graph $Q$ of girth $>3L$ from word-swapping involutions on reduced words of length $\le 3L$, assign cyclic voltages $q^j\pmod{q^m}$ with $q=6L+1$ (edge $0$ on a ring for connectivity), use balanced base-$q$ uniqueness to force zero signed edge counts for every cycle of length $\le 6L$, classify the support into two rings plus a single connecting path of length $d\in\{1\}\cup[3,L/2]$, and apply Case (3) to realize all lengths $4L+4d$.

---

## 6. Exact Cycle Lengths from Expansion and Disjoint Triangles

**Theorem 1.4.** If $H$ has order $n\ge 2$, max degree $\Delta$, and edge expansion $\ge \alpha>0$, then replacing each vertex by a disjoint triangle with each link having at least one unshared corner yields a simple cycle of every integer length $q\in[24D+12,\,4t/3]$, where $\rho=\alpha/\Delta$, $D=2\lceil\log n/\log(1+\rho/8)\rceil$, and $t=\lfloor\rho n/32\rfloor$.

*Proof summary (complete proof in [main.tex](main.tex) §6):* Set $\beta=\alpha/8$, $K=\alpha n/32$, choose the last admissible BFS prefix $P$ ($|U|\le n/28$), and form the connected reservoir $R=P\cup\{x\}$ ($\operatorname{diam}(H[R])\le D$). Under $t$ adaptive deletions with exhaustive $\beta$-pruning, any first crossing $|W|\ge n/2$ yields $|Z|=|U\cup W|\in[n/2,11n/14]$ with $|\partial_H Z|\le \frac{43}{224}\alpha n < \frac{3}{14}\alpha n$, contradiction. Growing a path $L$ from $R$ into the pruned core $A$ ($\operatorname{diam}(H[A])\le D$), stopping at the first step where $F(L) = |E(L)| + \#\text{active internal vertices}\ge 3q/4$, and closing via $R$ and $A$ yields a base $r$-cycle with $a\ge r/2$ active vertices satisfying $3q/4\le r+a < q \le \frac{4}{3}(r+a)\le r+2a$; lifting via [ML26, Thm. 4.4] attains exact length $q$.

**Corollary 6.1 (Balanced separator).** If $G$ avoids power-of-two cycles and contains pairwise disjoint triangles (each one degree-$4$ centre and two degree-$3$ vertices, with inter-triangle links from degree-$3$ vertices to centres—e.g. two-vertex degree-$3$ components paired with pairwise distinct degree-$4$ common neighbors inside an independent $\ge 4$-degree set), then every $m$-vertex subgraph $J$ of the triangle quotient with $m\ge 2$ admits a cut $|\partial_J S|\le 4|S|\sqrt{42000(\log m)/m}$ ($1\le|S|\le m/2$) and a balanced cut ($m/3$ to $2m/3$) crossing at most $4\sqrt{63000\,m\log m}$ edges.

---

## 7. Lean 4 Verification & References

[Main](../lean4/kernel/Main.lean) imports all $38$ modules of the kernel suite. The suite uses only `propext`, `Classical.choice` and `Quot.sound`. Its $17$ public audit targets include the global width-$3$ theorem, the unique terminal-preserving classification, both sharpness examples and the upper bound for abelian lifts. For the $60$-vertex example, exact width follows from the proved upper bound and the minimum-degree argument in §3.4.

The [bridge](../lean4/reflection/EgLean/Bridge.lean) proves equivalence of the two treewidth predicates for every $k$ and definitional equality of the two cycle predicates. It gives `erdos_gyarfas_tw4_of_check` with the same three standard axioms. The [unconditional width-$4$ result](../lean4/reflection/EgLean.lean) uses one additional native evaluation of `checkTw4Closure types4Pieces`, so it also trusts Lean's compiler and native execution. The checker normalizes the first child of least table index to one of $9{,}810$ first placements. The larger pair count in §4 belongs to the independent C++17 traversal.

The Lean conclusion at width four is the global cycle bound. The detailed local counts and sparse-cut consequences use the enumeration and the mathematical arguments in §4. The [reproduction guide](../lean4/README.md) gives separate commands for each trust level and an audit comparing every parsed Lean piece with [types4.json](../computation/types4.json).

### References
- **[Bu26]** M. C. Burkhart, *Odd-ordered Cayley graphs satisfy Erdős–Gyárfás*, arXiv:2611.05060 (2026).
- **[Cu26]** J.-F. Culus, *Power-of-two cycles in projective cubic graphs of large edge-width*, arXiv:2610.26403 (2026).
- **[DD26]** G. Ducoffe and B. Dumitru, *Towards a more structured search for Erdős–Gyárfás counter-examples*, arXiv:2609.28594 (2026).
- **[Ex14]** G. Exoo, *Three graphs and the Erdős–Gyárfás conjecture*, arXiv:1403.5636 (2014).
- **[FIS15]** J. Friedman, A. Izsak, and L. Silberman, *Abelian girth and girth*, arXiv:1511.03678 (2015).
- **[FK19]** L. Friedman and M. Krivelevich, *Cycle lengths in expanding graphs*, arXiv:1912.11011 (2019).
- **[Ga26]** D. Garcia, *Small graphs without power-of-two cycles: a lower bound of 24, a correction to a construction of Exoo, and explicit bounds for $f(k)$*, [arXiv:2609.04686](https://arxiv.org/abs/2609.04686) (2026).
- **[HS23]** Z. Hu and C. Shen, *Erdős–Gyárfás conjecture for $P_{10}$-free graphs*, arXiv:2308.05675 (2023).
- **[HSS24]** A. S. Hegde, R. B. Sandeep and P. Shashank, *Erdős–Gyárfás conjecture on graphs without long induced paths*, [arXiv:2410.22842](https://arxiv.org/abs/2410.22842) (2024).
- **[KW08]** C. A. Kelley and J. L. Walker, *LDPC codes from voltage graphs*, IEEE ISIT (2008), Prop. 4.4.
- **[ML26]** MathLab (C. Fang, sponsor), *Power-of-two cycles in Petersen covers and sparse graphs*, Hexagon 2612.01080v1 (2026).
- **[Tr26]** J. Tranquilli, *A 60-vertex lower bound for cubic bipartite counterexamples to the Erdős–Gyárfás conjecture*, arXiv:2608.02675 (2026).

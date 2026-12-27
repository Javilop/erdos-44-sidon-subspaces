# The excess lemma for Erdős 44

**Supplement of 27 December 2026** · [A reading map for Sections 8–13](#a-reading-map-for-sections-813)

[Article](paper.pdf) · [Statement in the source](paper.tex#L174-L225) · [Finite proof checks](formal/Audit.lean)

**Lemma.** Put $q=2^k$, $K=\mathbb F_{q^2}$ and let $U$ be any $k$-dimensional binary subspace of $K$. Write $U^*=U\setminus\{0\}$, $r(z)=|U^*\cap zU^*|$ for $z\ne0$, $e(z)=(r(z)-1)_+$ off $0,1$, and $e(0)=e(1)=0$. There exist absolute $\varepsilon>0$ and $k_0$ such that for every $k\ge k_0$ and every such $U$,

$$
B=\sum_{z\in K} e(z)\ \ge\ 42 q^{1+\varepsilon}.
$$

No deletion, Sidon hypothesis or window is assumed. The exponent and starting point are existential. Once a uniform bound $B\gg q^{1+\varepsilon_0}$ is known, any smaller positive exponent absorbs the factor 42 for sufficiently large $k$.

## Proof with the incidence inputs located

Use the [reciprocal-energy framework of Cinna Davis](https://github.com/1337isnot1337/solved-conjectures/issues/1589#issuecomment-7638148712). If the lemma fails, choose an increasing sequence of $k$ with $B\le q^{1+o(1)}$. In this argument $\lesssim$ permits a uniform factor $q^{o(1)}$ and $\asymp_*$ denotes both inequalities. The proof uses three internal results detailed below. **No external incidence estimate is needed for this lemma.**

1. **Energy and the field obstruction.** Let $S$ be the missing nonzero quotients. Counting ordered pairs gives $|S|=3q-4+B$. Both $S$ and $e$ are invariant under inversion off zero and translation by one. For any function $J$ with unnormalized additive transform in $q\mathbb Z$ and $M_J=\sum J^2>0$, [orthogonality and two applications of Cauchy–Schwarz](paper.tex#L375-L438) give
   $E(Y)\ge q^2|\sum_{x\in Y}J(x)|^4/M_J^3$, where $E$ counts ordered equal sums of two elements. Indeed at most $M_J$ Fourier coefficients can be nonzero. The [first conclusion of Section 3](paper.tex#L650-L701) gives $M_J\gg q^{1+\delta_0}$ for some absolute $\delta_0>0$ whenever $J\ge1$ on $S$. The [scaled version](paper.tex#L702-L745) says that an inverse- and translation-invariant $T\subset K\setminus\{0,1\}$ of size $L$ with $q^{c_0}\le L\le q$ and $E(Y)\gtrsim |Y|^4/L$ for every $Y\subseteq T$ meets a subfield of size $\asymp_* L$.

   **Where incidences enter both statements.** At scale $w=q$ or $L$, popular sums and the [dense graph lemma proved here](paper.tex#L451-L490) produce $A$ of size $\asymp_*w$ with $|A+A|\lesssim w$ and $E(A^{-1})\asymp_* w^3$. At the [conversion](paper.tex#L537-L583) use the identity in [Mohammadi, Lemma 23, p. 9](https://arxiv.org/pdf/1808.05543#page=9). Discard at most $2|A|^2$ zero-sum or repeated-parameter quadruples. The remaining quadruples give distinct incidences on $(A+A)^{-1}\times(A+A)^{-1}$ with at most $|A|^2$ lines. Hölder gives $\gtrsim w^5$ ordered collinear triples. The [common rectangles and field argument](paper.tex#L584-L649) and [reciprocal line bound](paper.tex#L399-L425) are proved in the paper. At scale $q$ choose $q$ points of $S$ outside $\mathbb F_q$. At scale $L$ assume the resulting field misses $T$. In either case the intersection required to have size $\asymp_* w$ has size $\lesssim w^{1/2}$.

2. **Concentration on the two possible small fields.** Each positive $r(z)$ is one less than a power of two. Counting repeated pairs gives [the bound](paper.tex#L900-L923) $r(z)(r(z)-1)\le3B/2$ off $0,1$, hence $\max e\lesssim q^{1/2}$. The [subfield lemma](paper.tex#L924-L1121) gives $\sum_{z\in G}|e(z)-c_G|=o(q)$ and $c_G|G|\lesssim q$ for fields $G$ of index three or four. These are the only fields corrected below. The line estimates for large and small parts in that lemma cost $\lesssim |G|q/w^2$ and $\ll |G|T+vB/T$. At index four take $v=w=q^{3/8}$ and $T=q^{7/16}$. At index three put $s=q^{1/3}$ and take $w=s^{1+\eta}$, $v=s^{1-\eta}$, $T=s^{1-\eta/2}$ for fixed $0<\eta<1$. The [middle range](paper.tex#L996-L1121) uses trace duality first in $K$, then inside $G$ at the planar endpoint. This is a separate internal argument.

3. **Correction and contradiction.** Take [the full function](paper.tex#L881-L897) $F=\mathbf{1}_S+2\mathbf{1}_{\{0,1\}}-e$, whose transform lies in $q\mathbb Z$ by the subgroup formula. Write $h$ for $e$ off the indicated fields and zero on them. Add $d_G\mathbf{1}_G$ for each such field, rounding $c_G$ to the nearest nonnegative multiple of $q/|G|$. The resulting $J$ still satisfies step 1. In the [Parseval comparison](paper.tex#L1123-L1180) rounding costs at most $q/2$ per frequency outside the common annihilator. If both fields occur, their intersection has size $q^{1/6}$ and the common annihilator has size $q$, costing $\lesssim q$ after normalization. Thus $q^{1+\delta_0}\ll M_J\asymp_*\sum h^2\lesssim q^{3/2}$.

   Choose [a dyadic level](paper.tex#L1181-L1209) $T=\{t\le h<2t\}$ with $L=|T|$ and $t^2L\asymp_* M_J$. On $T$, $J=-h$. Step 1 gives $E(Y)\gtrsim (q/(tL))^2 |Y|^4/L$ for every $Y\subseteq T$. Since $tL\le B$ and $E(T)\le L^3$, we get $tL\asymp_* q$. Therefore $q^{1/2-o(1)}\le L\le q^{1-\delta_0+o(1)}$. Apply the scaled statement with $c_0=1/3$. A subfield of size $\asymp_* L$ can only have index three or four, since the sizes are $q^{2/j}$ for integer indices $j$. Yet $T$ avoids both. This proves the lemma.

## Two separate transfers

- **[Deletion](paper.tex#L814-L880).** If surviving ordered quotient multiplicities off one are at most two and product multiplicities at most four, $m$ deletions give $B\le18m^2+72m^2/3=42m^2$. The first term counts columns with two holes. The second uses nine rectangles, two diagonals, at most four ordered opposite corners, and $r\ge3$ whenever $r>1$. [Integer Sidonicity in one period](paper.tex#L239-L255) allows two lifts per difference and two lifts times two orders per sum. Thus $m\ge d=q^{1/2+\varepsilon/2}$.
- **[Length transfer](paper.tex#L113-L162).** For $N=q^2-1$ and $N-\sqrt2\,qd\le M\le N$, compare $q-d$ with $\sqrt M\ge q-(1/\sqrt2+o(1))d$. For $M>N$ a hypothetical loss $cd$ with $0<c<1-1/\sqrt2$ forces $(M-N)/(qd)\to\lambda\in[0,2c]$ along a subsequence. The two endpoint counts with smoothing length $\lfloor q^{3/2}\rfloor$ give $1\le c+\lambda/2+\sqrt{c\lambda}\le(2+\sqrt2)c<1$. The [proper affine translates](paper.tex#L1211-L1249) use a different argument. Their [localized loss](paper.tex#L1459-L1518) is $2\eta(2hp/\sqrt\lambda+\sqrt{2h\Delta})+\eta^2$ with $h=1/5$, $\lambda=\lim M/N$, $\Delta=1-p^2$, $\eta=1-p\sqrt\lambda$.

## Where the optional external estimates are used

Only the separate explicit collision exponent in Section 4 uses the following replacements.

- At [lines 753–766](paper.tex#L753-L766), [Reiher–Schoen, Theorem 1.2](https://arxiv.org/pdf/2308.10245#page=2) with energy parameter $R^3$ and tolerance $1/4$ gives $n=|A|\gg qR^{-3/2}$ and $|A+A|\ll R^{12}n$.
- At [lines 767–810](paper.tex#L767-L810), [Mohammadi, Theorem 2, (12) and (14)](https://arxiv.org/pdf/1808.05543#page=4) is applied with ambient size $q^2$, $X=(A+A)^{-1}$ and at most $n^2$ lines. Each affine subfield intersection must be $\ll\max(|G|^{1/2},|X|^{51/52})$. The paper checks this using $R\le q^{1/8000}$. The resulting bound is $O(n^2+(|X|^{173/104}+q^{-2/285}|X|^{476/285})n^{4/3})$. The exponent $1/8000$ belongs to that collision estimate only.

The [companion prefix paper](https://github.com/Javilop/erdos-44-sidon-prefixes/blob/851fc085f8aba4652093a2e957993fea0d722a44/paper.pdf) uses a separate genus-one estimate for the four-mark constant $25/24-5/(8e)$. That step needs its own review. The excess lemma is a written asymptotic proof, independent of that estimate. The original coefficient-one question remains open.

## A reading map for Sections 8–13

The [statement and attribution](paper.tex#L1211-L1270) separate two
claims. Write $K=\mathbb F_{q^2}$, $H=\mathbb F_q$, $N=q^2-1$ and fix a
generator $g$ of $K^*$. A window consists of the labels $1\le i\le M$
for which $g^i\in D$, with $D=a+U$, $|U|=q$, $a\notin U$, $U$ additive.
Sidonicity means uniqueness of positive **integer** differences.
Throughout $M\ge0.9N$.

* For $U\ne bH$ every Sidon subset of the window has size at most
  $(0.9999+o(1))\sqrt M$. Sections 9–12 treat $M\le N$. The first
  paragraph of Section 13 removes that upper limit.
* For a Sidon set containing $\{1,2,5,7,21\}$ the same bound holds on its
  intersection with any such window. Only $U=bH$ needs another argument,
  in the rest of Section 13.

The geometry, line variance, three-arc method and the signed comparison
come from Davis and collaborators as credited in Section 8. The window
estimate uses a localized count of deleted pairs. None of these steps
uses the companion paper's genus-one bound.

### 9. Direction count and the two lifts

Use the maximal field of scalars $F$ of $U$, $r=|F|$.
For $z\ne0,1$ let $s_D(z)$ count ordered pairs $x=zy$ in $D$.
The [affine intersection](paper.tex#L1274-L1313) is a singleton exactly
for $z\in S$, the complement in $K^*$ of the quotients of nonzero
elements of $U$. In fact $U\cap zU=0$ gives complementary spaces.
Otherwise a nonempty intersection has at least $r$ points. For
$X=\{g^i:i\in B\}$ with $M\le N$ the map is injective and $s_X(z)\le2$
because a nonzero residue has two possible signed lifts in $(-N,N)$.
This argument works in odd characteristic too.

The required geometric bound is $|S|\le q^2(1-1/r)$. One can check it
without the cited external geometry results using the appendix.

1. [Lines 1674–1707](paper.tex#L1674-L1707) give two consecutive
   Frobenius bases. A minimal nonempty proper tight row set would
   partition the indices into translated blocks whose spans are a direct
   sum. The linearized polynomial for $U$ would then have only powers
   indexed by multiples of the block modulus, contradicting maximality of $F$.
2. [Lines 1709–1724](paper.tex#L1709-L1724) use this strict rank bound
   to exchange along a shortest directed path. A coefficient skipping
   ahead shortens the path, hence the two replacement matrices are
   triangular on the changed rows.
3. [Lines 1726–1753](paper.tex#L1726-L1753) use the two new bases in
   the determinant minor. Distinct choices have different powers of
   $Z$, so they cannot cancel. The nonzero coefficient vanishes on $S$
   and its degree is at most $q^2-q^2/r$.

### 10. All scalar fields of size at least three

[Lines 1317–1360](paper.tex#L1317-L1360) call a pair bad if its
ratio is outside $S$. At least $L=q(q-1)-|S|\ge q(q-r)/r$ ordered
pairs are bad. The retained set keeps at most $2L/r$ of them. For
$r=3,4,5$ the lost proportion is at least $(r-2)/r^2-o(1)\ge1/9-o(1)$.
Thus $|X|/\sqrt M\le\sqrt{80/81}+o(1)$.

For larger $r$ average on the bad affine lines. Each has $r(r-1)$
ordered pairs and badness propagates along the whole line since a bad
pair belongs to some common $cU$. The second factorial moment of the
retained count is at most $2(r-1)$, giving mean fraction at most
$(1+\sqrt{8r-7})/(2r)\le5/8$. The variance on **all** lines,
divided by the lower bound on the number of bad lines and by $r^2$,
gives mean square deviation there at most $p(1-p)$ for $p=|X|/q$.
Thus $p-\sqrt{p(1-p)}\le5/8$, which excludes $p\ge0.93$.

### 11. The upper bound when the scalar field is binary

In [lines 1364–1429](paper.tex#L1364-L1429), the character estimate
for $(t,u)=(\tau(z),\tau(1-z))$ is uniform in the generator. The
off-diagonal change of variables gives squared sum either $q^2$ or
$1$ for any fixed nontrivial frequency pair once $q$ is large.
Average over the entire field excluding zero and one, without assuming
equidistribution on $S$. In characteristic two, the three transforms
$z,1-z,z/(z-1)$ permute $S$ individually. If $W$ counts short arcs
of radius $h=1/5$ among $t,u,t-u$, use

$$
 \sum_{z\in S} W \le |S|+\sum_{z\ne0,1}(W-1)_+ .
$$

Pair intersections have area $4h^2$, and the triple intersection
has area $3h^2$. The excess has mean $12h^2-3h^2=9h^2$. Divide by
three to get the upper bound $43/150+o(1)$ on the singleton short arc,
with normalization by $N$.

### 12. The lower bound from actual integer differences

* [Weak limit, lines 1433–1473](paper.tex#L1433-L1473). Smoothing at
  fixed width $b$ costs $o(1)$ on the diagonal. The off-diagonal
  triangular sum costs at most $N/q^2$ by integer Sidonicity. Take the
  weak limit first, then let $b$ decrease to zero. Now $p$ denotes
  the limit of $|B|/\sqrt M$, $\lambda=\lim M/N$, and the density
  decomposes as $f=p e+v$ with $e$ the normalized constant on
  $[0,\lambda]$, $v\perp e$, $\|v\|_2^2\le\Delta=1-p^2$.
* [Signs, lines 1474–1489](paper.tex#L1474-L1489). A positive signed
  contribution means exactly one of the two integer lifts occurs.
  A nonsingleton fibre has then lost at least one representation.
  The residue and its inverse together count each positive difference
  with twice its sign.
* [Deleted endpoints, lines 1491–1518](paper.tex#L1491-L1518).
  Write $\eta=1-p\sqrt\lambda$. For one omitted and one retained
  endpoint, the retained endpoint lies in an arc of length $2h$.
  Cauchy–Schwarz bounds the $v$ contribution by $\sqrt{2h\Delta}$
  even for a wrapping arc, whose pieces have total length at most
  $2h$. The discrete bound is uniform by compactness of starting
  points and absence of boundary atoms. Count both orientations.
  Two omitted endpoints cost at most $\eta^2$. The total normalized
  loss is at most $2\eta(2hp/\sqrt\lambda+\sqrt{2h\Delta})+\eta^2$.
* [Kernel and margins, lines 1520–1568](paper.tex#L1520-L1568).
  Integrating the signed kernel against $e$ twice gives
  $2-\lambda-17/(25\lambda)$. Its absolute row and column masses
  are at most $2h$ and the signed row mass is between zero and $2h$.
  Subtracting $he$ from $Te$ in the cross term thus costs at most
  $2hp\sqrt\Delta$, and the pure error at most $2h\Delta$.
  The margin at $p=1$ increases on $[0.9,1]$ since each positive
  term in its derivative is minimized at 1. Its lower endpoint
  exceeds $0.01$. For $p\ge0.9999$ the total deterioration is below
  $0.008$, using $4h\Delta+2h\sqrt\Delta+3(1-p)+2\eta\sqrt{2h\Delta}$.
  At $\lambda=1$ the initial margin $1/30$ also beats the cost
  $0.023$ for $p\ge0.999$.

The [extra linear case](paper.tex#L1570-L1576) has no singleton fibres
by scaling when $r\ge3$. The binary linear case remains outside this
particular proportional estimate.

### 13. Longer windows and the exceptional affine lines

[Lines 1580–1601](paper.tex#L1580-L1601) count repeated labels.
Writing $m=|B|$, $x=M/N$, the inequality $m^2/q-m\le2x$ gives
$(m/q)^2\le m/q+2x/q$. Since $m/q$ is bounded below by a positive
constant times $\sqrt x$ in a proposed counterexample, $x$ is bounded.
In the limit $p\sqrt\lambda\le1$. For $p\ge0.9999$ this forces
$\lambda-1<0.00021$. The $L^2$ bound leaves less than $0.0005q$
marks beyond the first period, up to $o(q)$. The first period alone
contradicts the full-period bound.

For $D=a+bH$, use the [five-mark identity](paper.tex#L1603-L1626).
The combination of $F_6$ and the remainder of $F_{20}$ equals one over
the integers, so reduction in any characteristic still excludes one
prefix mark $c$. The [triple count](paper.tex#L1628-L1668) needs this
mark in the ambient Sidon set, even though it lies outside the host.
Only one choice of $x$ can have $x/g^c\in H$. Of the other triples,
each discarded label costs at most $1+1+2$ occurrences. If at least
$0.99q$ host marks survive, at least $0.96q-O(1)$ triples remain.
Integer Sidonicity forces the wrap $i+j=N+c+l$ in every one of them.
The left sum divided by $qN$ is at most $1+o(1)$, the right at least
$0.96+(0.96-0.50)/4-o(1)=1.075-o(1)$. Full-period equidistribution
also bounds the shorter window by $(\lambda+o(1))q$. Combining these
bounds gives a ratio at most $\sqrt{0.99}+o(1)$.

This reading map was prepared by OpenAI Codex for Javi Lopez. It is
an author-side explanation of the written argument. The general
coefficient-one extension problem remains open.

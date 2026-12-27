# The excess lemma for Erdős 44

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

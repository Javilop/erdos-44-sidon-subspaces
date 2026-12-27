# The genus-one count for four prescribed Sidon marks

[Companion paper](https://github.com/Javilop/erdos-44-sidon-prefixes/blob/851fc085f8aba4652093a2e957993fea0d722a44/paper.pdf) · [Theorem 1](https://github.com/Javilop/erdos-44-sidon-prefixes/blob/851fc085f8aba4652093a2e957993fea0d722a44/paper.tex#L51-L84) · [Section 5](https://github.com/Javilop/erdos-44-sidon-prefixes/blob/851fc085f8aba4652093a2e957993fea0d722a44/paper.tex#L322-L702) · [Finite checks](check-genus-one.py)

**Claim.** Fix $N$ and a four-element set $A\subseteq[1,N]\cap\mathbb Z$ whose unordered pair sums, including doubles, are distinct. Let $E_{A,N}(M)$ be the largest size of a Sidon subset of $[1,M]\cap\mathbb Z$ with intersection **exactly** $A$ with $[1,N]$. Then

$$
\liminf_{M\to\infty}\frac{E_{A,N}(M)}{\sqrt M}
\ \ge\ \frac{25}{24}-\frac5{8e}>0.8117420159.
$$

This gives the eventual bound for every strictly smaller coefficient. The argument is independent of the coset obstruction and does not settle the coefficient-one question.

**What the curve counts.** A conflict is an equality $x+y=z+a_\star$ with three large marks and the one unembedded small mark $a_\star$. Deleting the result $z$ can also destroy a second conflict using $z$ as a summand. If both summands of the second conflict are results, these savings compete. The line counts chains of conflicts. A genus-one curve counts exactly the extra choice required to correct for competing savings. Its contribution is a simplex moment divided by **eight**, as derived in step 6.

## 1. The line, the partner and the result

[Setup](https://github.com/Javilop/erdos-44-sidon-prefixes/blob/851fc085f8aba4652093a2e957993fea0d722a44/paper.tex#L107-L127) · [Trace construction](https://github.com/Javilop/erdos-44-sidon-prefixes/blob/851fc085f8aba4652093a2e957993fea0d722a44/paper.tex#L166-L205)

Take sufficiently large odd primes $q$, put $L=q^2+q+1$, $K=\mathbb F_{q^3}$ and $W=\ker\operatorname{Tr}_{K/\mathbb F_q}$. Write $T$ for the open subset of $\mathbb P K$ of nonzero norm, with multiplication induced by $K$. Its rational points form the cyclic group $K^\times/\mathbb F_q^\times$ of order $L$. For an isomorphism $\ell$ of this group onto $\mathbb Z/L\mathbb Z$ put $\phi=u+\ell$ and $D=\phi(\mathbb P W(\mathbb F_q))$.

Every nonzero ordered difference occurs once in $D$. Indeed the trace annihilator of $W$ is $\mathbb F_q$, so a non-scalar multiple of $W$ is a different plane and intersects it in one projective point. Thus $D$ has $q+1$ marks and is Sidon modulo $L$.

Step 3 places three prescribed marks in $D$ and keeps $a_\star$ outside. Take $\ell(\alpha)=a_\star-u$. The partner $Y=JX$ is determined by

$$
\operatorname{Tr}(XY/\alpha)=0,\qquad
P(X)=X(JX)/\alpha,\qquad
\phi(P(X))=\phi(X)+\phi(JX)-a_\star\pmod L.
$$

The form on $W$ is nondegenerate since a radical vector would be in $\alpha\mathbb F_q$ and $\alpha\notin W$. Taking the orthogonal line gives a projective linear involution $J$, nonidentity by polarization in odd characteristic. This is [Davis's partner construction](https://itsdavis.com/solved-conjectures/docs/erdos-kruckeberg-research/#character-sums-for-singer-sets).

In split coordinates over the algebraic closure, multiplication is coordinatewise and the line has equation $\sum X_i=0$. Each nonzero vector on it has at least two nonzero coordinates. Hence the quadratic map $P$ defined using a linear lift of $J$ has no base point, even geometrically. It has degree two and satisfies $PJ=P$. It is separable, the quotient by $J$, with two ramification points given by the fixed points of $J$. Denote their images by $\mathcal B$.

## 2. The single character estimate needed twice

[Lang cover and trace argument](https://github.com/Javilop/erdos-44-sidon-prefixes/blob/851fc085f8aba4652093a2e957993fea0d722a44/paper.tex#L335-L402)

On a smooth projective geometrically integral curve of genus $g$ over $\mathbb F_q$, remove a Frobenius-stable set of $b_0>0$ geometric points to form $U$. Let $f:U\to T$ be defined over $\mathbb F_q$. For a character $\psi$ of order $d'$ on $T(\mathbb F_q)$ it suffices to find one geometric point with

$$
(\operatorname{ord}(f_1/f_3),\operatorname{ord}(f_2/f_3))=(m,0),
\qquad d'\nmid m.
$$

Then the sum of $\psi(f(Q))$ over $Q\in U(\mathbb F_q)$ has absolute value at most $(2g-2+b_0)\sqrt q$.

* In the embedding order $1,q,q^2$ the Frobenius morphism sends $[r:s:1]$ to $[1:r^q:s^q]$. The Lang map divides this by $[r:s:1]$. Its two ratios are $u'=1/(rs^q)$ and $v'=r^q/s^{q+1}$. Thus $s^L=(v'(u')^q)^{-1}$ and $r$ is recovered uniquely.
* Pull back with $u'=f_1/f_3$, $v'=f_2/f_3$. The right side has order $-qm$. The local unit has an $L$-th root over the completed geometric local ring since $q$ is coprime to $L$. The inertia subgroup has order $L/\gcd(L,m)$. In the cyclic deck group it lies in the kernel of $\psi$ exactly when $d'\mid m$. All ramification is tame.
* Take geometric compactly supported cohomology with algebraically closed characteristic-zero $\ell'$-adic coefficients, $\ell'\ne q$. The character summand of the finite étale direct image with trace $\psi\circ f$ is rank one and geometrically nonconstant by inertia. Taking the dual character if required by a Frobenius convention leaves this test unchanged. Affineness and duality kill $H_c^0,H_c^2$. The tame Euler characteristic gives $\dim H_c^1=2g-2+b_0$. See [Ngô, §§1.1–1.3, especially Lemma 1.2.1 and Theorem 1.3.1](https://math.uchicago.edu/~ngo/PCMI.pdf#page=3) for the trace formula, Lang characters and Euler characteristic.
* On the smooth projective completion of the pulled-back cover, all $H^1$ eigenvalues have absolute value $\sqrt q$ by [Weil's theorem for curves, also Deligne I, Theorem 1.6](https://www.numdam.org/item/PMIHES_1974__43__273_0.pdf#page=5). For permuted components apply this to a power of Frobenius and take roots. The exact sequence for the boundary adds only eigenvalues of absolute value one. The same bound holds on the character summand, so the trace formula gives the estimate. Connectedness of the pulled-back cover was unnecessary.

## 3. Choosing an embedding with the required branch condition

[Embedding](https://github.com/Javilop/erdos-44-sidon-prefixes/blob/851fc085f8aba4652093a2e957993fea0d722a44/paper.tex#L404-L483) · [Branch calculation](https://github.com/Javilop/erdos-44-sidon-prefixes/blob/851fc085f8aba4652093a2e957993fea0d722a44/paper.tex#L485-L532)

Write $A=v+\sigma\{0,a,b,d\}$ with $\sigma=\pm1$, $0<a<b/2$, $0<d<b$, $d\ne a$, and $a_\star=v+\sigma d$. Use both endpoints and one interior mark for the triple. Reflection is allowed and a midpoint would violate Sidonicity.

Following [Sawin](https://mathoverflow.net/questions/501983/can-every-sidon-set-of-size-3-be-extended-to-a-finite-perfect-difference-set), put $c=\gcd(a,b)$ and take the curve $\Gamma$ with equation

$$
\frac{\det\begin{pmatrix}1&1&1\\z_1^a&z_2^a&z_3^a\\z_1^b&z_2^b&z_3^b\end{pmatrix}}
{\prod_{i<j}(z_j^c-z_i^c)}=0.
$$

This is a symmetric homogeneous polynomial of degree $a+b-3c>0$, since the numerator is alternating in the $z_i^c$. It descends through the cyclic Frobenius permutation. It is geometrically irreducible for $q>b$ by [Monge, §§4.1–4.4](https://arxiv.org/pdf/0903.3192#page=5) with his $(A,B,d)=(b,a,c)$, since $q\nmid ab(b-a)$. A short verification including the case $c>1$ is given below.

At $Z_0=[1:\rho:0]$ for $\rho$ of order $b-a$, the denominator is nonzero as $c<b-a$. On the coordinate line the numerator is $z^b-z^a$ with a simple zero at $\rho$. Thus the point is smooth and the third coordinate vanishes simply. A permutation gives a first-coordinate zero with orders $(1,0)$.

On the normalization remove points over coordinate lines and singularities. For $D_\Gamma=\deg\Gamma$ the genus is at most $(D_\Gamma-1)(D_\Gamma-2)/2$. Bézout with the lines and a nonzero partial derivative bounds the number of removed points in terms of $A$, allowing at most $D_\Gamma$ branches per point. Apply step 2 to the inclusion on this open curve for each nontrivial character. The trivial sum is $q+O_A(\sqrt q)$ by Hasse–Weil. In the cyclic group the generator indicator is $\sum_{r\mid L}\mu(r)r^{-1}\sum_{\psi^r=1}\psi(t)$ since the inner average detects $r$-th powers. This gives

$$
q\,\frac{\varphi(L)}{L}+O_A(\tau(L)\sqrt q)=q^{1-o(1)}
$$

generators, using $L/\varphi(L)\le\tau(L)=L^{o(1)}$. Thus we may avoid any further bounded number of points.

Represent a generator by $\zeta\in K^\times$ and $z=(\zeta,\zeta^q,\zeta^{q^2})$. Put

$$
(h_1,h_2,h_3)=(z_2^a-z_3^a,z_3^a-z_1^a,z_1^a-z_2^a),\qquad \alpha=h\zeta^d.
$$

These are conjugates of $h\ne0$ since $\zeta^a$ is nonscalar. Orthogonality to the three rows gives $h,h\zeta^a,h\zeta^b\in W$. Take $\ell(\zeta)=\sigma$ and $u=v-\ell(h)$. At $Z_0$ the forms $\alpha_i=h_i z_i^d$ equal $(\rho^a,-\rho^d,0)$. Their sum is nonzero since $0<|a-d|<b-a$, and $\alpha_2+\alpha_3\ne0$. Thus both conditions can be imposed on the generator by Bézout. The first makes $a_\star$ external.

**Disjoint branch sets.** In coordinates $r_i=X_i/\alpha_i$ take $x=r_2/r_1$. Eliminating $r_3$ from $\sum\alpha_i r_i=0$ gives the partner equation
$\alpha_2(\alpha_2+\alpha_3)xy+\alpha_1\alpha_2(x+y)+\alpha_1(\alpha_1+\alpha_3)=0$.
Consequently

$$
J(x)=\frac{sx-2p}{2x-s},\quad
P(x)=xJ(x),\quad s=\frac{-2\alpha_1}{\alpha_2+\alpha_3},\quad
p=\frac{\alpha_1(\alpha_1+\alpha_3)}{\alpha_2(\alpha_2+\alpha_3)}.
$$

The fixed points solve $x^2-sx+p=0$. Their squares give the branch values, the roots of $H(x)=x^2-(s^2-2p)x+p^2$. Test the resultant of the two **homogenized** quadratics $H(x)$ and $(2x-s)^2H(J(x))$. At $Z_0$, writing $r=\alpha_1/\alpha_2\ne0,-1$, these specialize to

$$
(x-r^2)^2,\qquad 4r^2(1+r)^2(x+r)^2.
$$

There is no common projective root. Only the cleared polynomial test is specialized here, so no invertibility at this boundary point is needed. By Bézout we can also avoid the zeros of that resultant. For the chosen generator $J$ is invertible and $\mathcal B\cap J(\mathcal B)=\varnothing$.

## 4. Why the competing choices lie on one genus-one curve

[Curve and ramification](https://github.com/Javilop/erdos-44-sidon-prefixes/blob/851fc085f8aba4652093a2e957993fea0d722a44/paper.tex#L534-L550)

Use $C=\{(X,Y):P(Y)=JP(X)\}$ on the product of two projective lines. The maps to the target have disjoint branch sets, so at least one is unramified at each point of the fiber product. This proves smoothness. Over the algebraic closure the two quadratic function field extensions are distinct by their branch sets and hence linearly disjoint. Both projections are finite flat of degree two by base change. Thus the generic field gives a single geometric component with no extra vertical component.

Each of the two branch values of $P$ has two distinct unramified preimages under $JP$. Above these four points of the $X$-line the projection from $C$ has simple ramification, with no others. Riemann–Hurwitz gives $2g-2=2(-2)+4=0$. In particular $|C(\mathbb F_q)|=q+1+O(\sqrt q)$.

## 5. Joint distribution, including the dependent extra point

[Fourier modes](https://github.com/Javilop/erdos-44-sidon-prefixes/blob/851fc085f8aba4652093a2e957993fea0d722a44/paper.tex#L552-L609)

Put $W_i=J\circ P^i$ for $i\ge1$. For fixed $j\ge0$ use the list $X,JX,W_1(X),\ldots,W_j(X)$ on the line. For $j\ge1$ use the same list with $Y$ appended on $C$. As the rational points of each domain are sampled uniformly and $q\to\infty$, the phases $\phi(\cdot)/L$ modulo one tend jointly to uniform measure on the respective tori.

Here is the noncancellation check. Let $T_i$ be the point of the split trace line with coordinate $i$ zero, and $U_i=J^{-1}T_i$. If $JT_i=T_k$ for $k\ne i$, the product would have exactly one nonzero coordinate, contradicting trace zero. If $JT_i=T_i$, it fixes the three conjugates, also impossible. Hence $P(T_i)=P(U_i)=T_i$. All sets

$$
\{T_i\},\qquad (P^l)^{-1}(U_i)\quad(l\ge0,\ 1\le i\le3)
$$

are pairwise disjoint, since one step after a visit to $U_i$ the orbit stays at $T_i$. With $0\le l\le j$ these are exactly the coordinate-zero sets of the listed line maps.

For any fixed nonzero integer frequency vector take the product $f$ of the maps to their respective powers, omitting all coordinate zeros from the domain. The omitted set is Frobenius-stable of size $O_j(1)$ by degree. All maps take rational points to rational points of the line, so none of these omitted points is rational. Up to a constant phase the summand is $\psi(f)$ for $\psi(t)=\exp(2\pi i\ell(t)/L)$ of order $L$.

* On the line take a first-coordinate zero of any active map. Only that map contributes because neither of its other coordinates vanishes there. With zero $Y$ frequency on $C$, pull back such a point along the projection to $X$, multiplying orders by at most two.
* For nonzero $Y$ frequency and zero $W_1$ frequency, take a point above $Y=T_1$. For both frequencies nonzero take a point above $Y=U_1$. In **both** cases $W_1(X)=P(Y)=T_1$, so $P(X)=U_1$ and all other line maps have no zero coordinate there. In the first case only $Y$ contributes. In the second only $W_1$ contributes since $U_1$ has no zero coordinate.

Thus the orders are $(m,0)$ with $0<|m|<L$ for large $q$, since the frequencies and degrees are fixed. Step 2 gives $O_j(\sqrt q)$ for each such mode once $q$ is sufficiently large. Divide by $q+1$ on the line or by $|C(\mathbb F_q)|$ on the curve and apply Weyl's criterion.

## 6. Ordered counts and their multiplicities

[Path and competing-child counts](https://github.com/Javilop/erdos-44-sidon-prefixes/blob/851fc085f8aba4652093a2e957993fea0d722a44/paper.tex#L611-L670)

Take representatives in $[1,L]$, retaining only those above $2N$ in a set $B$. Each of the three embedded marks is excluded. Modular Sidonicity therefore forces any conflict $x+y=z+a$ with $x,y,z\in B$, $a\in A$ to use $a=a_\star$. Count each unordered pair once. Distinct conflicts have distinct results $z$. A conflict is a child if its result is a summand of a parent conflict. Each has at most one parent by uniqueness of $J$ and at most two children. Results strictly increase towards the parent. Depth counts steps to the root, whose depth is zero.

Write $A_j$ for the number of conflicts of depth at least $j$ and $B_j$ for the number of parents with two distinct children of depth at least $j$ ($j\ge1$). The latter condition applies to the **children**, which have the same depth.

**Chains.** Let $x,y,w_i$ represent $X,JX,W_i(X)$, respectively. When these all exceed $2N$ the condition for a conflict and at least $j$ parent steps is exactly

$$
x+y+\sum_{i=1}^{j} w_i-(j+1)a_\star\le L.
$$

The partial results have the correct residues by $P$, exceed $2N$, and increase. Thus the last inequality prevents every wrap. Conversely an actual chain obeys this inequality by telescoping. For fixed $j$, the small representatives cost $O_{j,N}(1)$ parameters by degree. Diagonals at any fixed step cost $O_j(1)$ as they require a preimage of a fixed point of $J$. Both statements also hold on $C$.

After scaling by $L$, the limiting region is the unit simplex in $n=j+2$ variables. The moving thresholds converge and the limiting boundaries have measure zero, so fixed inner and outer approximations justify using step 5. Dividing by two for the initial ordering gives $A_j/q\to a_j=1/(2(j+2)!)$.

**Two children.** The first parent uses $P(X)$ and $W_1(X)$. Away from diagonals its second summand is a distinct result exactly when a pair $Y,JY$ gives it as an integer result. This requires $P(Y)=W_1(X)$, the equation of $C$. If $y'$ represents $Y$, the required other summand is $w_1+a_\star-y'$. It has the correct residue, and both are in $(2N,L]$ exactly when

$$
2N<y'<w_1+a_\star-2N.
$$

Indeed $w_1\le L$ and $a_\star\le N$ make the two upper bounds automatic under these strict inequalities. The limiting extra coordinate ranges from $0$ to $t_3=w_1/L$. The volume is

$$
\int_{\sum t_i\le1,\ t_i\ge0} t_3\,dt
=\frac{1}{(n-1)!}\int_0^1 t(1-t)^{n-1}\,dt
=\frac{1}{(j+3)!}.
$$

There are two choices of first child and two orders for each child's summands. Interchanging children swaps the two summands of the parent, preserving its result by $PJ=P$, and all subsequent steps are forced. Conversely each such ordered point determines one parent. This proves

$$
\frac{B_j}{q}\ \longrightarrow\ \frac{1}{8(j+3)!}=\frac{a_{j+1}}4.
$$

## 7. Deletions and the limit

[Matching and summation](https://github.com/Javilop/erdos-44-sidon-prefixes/blob/851fc085f8aba4652093a2e957993fea0d722a44/paper.tex#L672-L702)

For each odd $j$ up to a fixed cutoff $D_0$, pair each depth-$(j-1)$ parent having children with one of its children. The number of pairs is the number of children of depth exactly $j$ less one for each such parent with two children, hence

$$
(A_j-A_{j+1})-(B_j-B_{j+1}).
$$

No conflict is used twice by depth parity and uniqueness of the parent. Delete the shared mark in each pair and one summand of every unpaired conflict. This costs at most $A_0$ minus the number of pairs. For equal mixed sums delete one endpoint in $B$ of each positive difference of $A$ that occurs in $B$, at most six by Sidonicity. Sums in $A+A$ are at most $2N$. Thus adjoining $A$ now gives the required Sidon extension.

Take the largest prime $q$ with $L\le M$. The prime number theorem gives $q\sim\sqrt M$. We started with $q+1-O_N(1)$ large marks. Since $a_0=1/4$, step 6 yields

$$
\liminf\frac{E_{A,N}(M)}{\sqrt M}
\ge \frac34+\sum_{\substack{1\le j\le D_0\\j\ \mathrm{odd}}}
\left(a_j-a_{j+1}-\frac{a_{j+1}-a_{j+2}}4\right).
$$

Take $D_0\to\infty$ **after** the liminf. No estimate uniform in chain length is needed. By the exponential series $S=\sum_{j\ge1,\ j\ \mathrm{odd}}(a_j-a_{j+1})=1/4-1/(2e)$. The shifted sum is $a_1-S$ by telescoping. Thus the bound is $3/4+S-(1/12-S)/4=25/24-5/(8e)$. Already $D_0=11$ gives $4245976910663/5230697472000>0.8117420159$.

## Irreducibility check for step 3

Here are details of the [Monge argument](https://arxiv.org/pdf/0903.3192#page=6) specialized to $b>2a$ over the algebraic closure. Write $F(X,Y,Z)$ for the quotient defining $\Gamma$.

**Case $a>c$.** Multiply $F$ by $(Z^c-X^c)(Z^c-Y^c)$. Up to sign the result is

$$
Z^b\frac{X^a-Y^a}{X^c-Y^c}
-Z^a\frac{X^b-Y^b}{X^c-Y^c}
+X^aY^a\frac{X^{b-a}-Y^{b-a}}{X^c-Y^c}.
$$

The three displayed quotients in $X,Y$ have simple, pairwise disjoint linear factors since the pairwise gcds of $a,b,b-a$ are $c$. For any linear factor of the last quotient the constant term vanishes simply, and reduction modulo that factor gives a zero at $Z=0$ of order $a$. Exactly one irreducible factor must account for this, so its $Z$-degree is at least $a$. Similarly, reversing in $Z$ at each linear factor of the first quotient forces degree at least $b-a$. Neither removed binomial contributes to these vanishings. Since $\deg_Z F=b-2c$, every one of these requirements falls on a single irreducible factor $G$ of $F$. Its leading coefficient contains all $a-c$ factors of the first quotient, so $\deg G\ge b-c>\deg F/2$. Symmetry fixes $G$ up to scalars. The complementary homogeneous factor is also symmetric up to scalars, has constant leading coefficient in $Z$ and has a monomial at $Z=0$. If of positive degree, its pure $Z$ power would force both pure $X$ and pure $Y$ powers, impossible. Hence $F$ is irreducible.

**Case $a=c$.** Set $k=b/c>2$. Then $F=h_{k-2}(X^c,Y^c,Z^c)$ for the complete homogeneous polynomial $h_m$ (expand the determinant, or use the generating function $\prod_{t=X,Y,Z}(1-tw)^{-1}$). The coordinate lines meet this curve simply, since on $Z=0$ the quotient is $(X^{c(k-1)}-Y^{c(k-1)})/(X^c-Y^c)$. Elsewhere the power map is étale. A singularity of $h_{k-2}$ off the coordinate lines would imply $h_{k-3}=0$ by summing the three derivatives to get $k h_{k-3}$. Subtracting $Xh_{k-3}$ and permuting shows all three coordinates distinct with equal $(k-1)$-st powers. For the determinant with exponents $0,1,k$, the derivative in $Z$ there is, up to sign, $(k-1)(X-Y)Z^{k-1}\ne0$ and the Vandermonde is nonzero. This contradicts singularity. Smoothness implies irreducibility by Bézout.

## Reproducible finite checks

Run `python3 -IB check-genus-one.py` with Python 3.8 or later. The script constructs examples from powers of a root of $u^3-u-\beta$, using the trace recurrence with initial values $3,0,2$. It checks the full difference set, the branch resultant over the cubic field and the curve point count against Hasse's bound. It compares modular path counts with direct integer enumeration for every depth present and the first empty depth. The comparison retains diagonal children at multiplicity one instead of two. It then verifies the matching and every final pair sum.

| $q$ | $A_0,A_1,\ldots$ | $B_1,B_2,\ldots$ | Matched pairs |
|---:|---|---|---:|
| 61 | 14, 5, 1, 0 | 1, 0, 0 | 3 |
| 107 | 25, 8, 3, 0 | 1, 1, 0 | 5 |
| 317 | 82, 30, 7, 2, 0 | 3, 1, 1, 0 | 22 |

The first example includes a diagonal child competing with another child. A separate negative control at $q=79$ has zero resultant. The rational checks include the cutoff and alternating-series bounds for the decimal. The character estimate, equidistribution and limiting argument are mathematical proofs above, outside the scope of these tests.

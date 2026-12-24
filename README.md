# How many marks must a Sidon set lose in a finite-field construction?

**Javi Lopez · 24 December 2026**

[Article](paper.pdf) · [LaTeX](paper.tex) · [Proof guide](CHECKING.md) · [Lean statements](formal/Audit.lean) · [GitHub Actions](https://github.com/Javilop/erdos-44-sidon-subspaces/actions)

A partial result on [Erdős 44](https://erdosproblemaday.com/problem/44). A Sidon set has distinct unordered pair sums, including repeated summands. Erdős asks whether **every** fixed finite Sidon prefix can be extended, keeping the prefix unchanged, to size at least $(1-\delta)\sqrt M$ for any $\delta>0$ and some larger $M$.

## What this excludes

Take any prime power $q$, a generator $g$ of the multiplicative group of the field with $q^2$ elements, and any additive coset $D$ of size $q$. Mark the integers $i$ for which $g^i\in D$. Put $N=q^2-1$. There is an absolute $0<\eta<1/2$ such that, writing $d=q^{1/2+\eta}$, every Sidon set $C\subseteq [1,M]$ containing the prefix $\{1,2,5,7,21\}$ satisfies

$$
\left|\{i\in C:g^i\in D\}\right|
\le \sqrt M-\big(1-1/\sqrt 2-o(1)\big)d
\qquad(M\ge N-\sqrt{2}\,qd).
$$

For a coset missing zero we prove the stronger bound $(0.9999+o(1))\sqrt M$ for every $M\ge0.9N$. These errors are uniform as $q$ grows. The result allows additional marks outside the coset. It precludes getting within $o(d)$ of $\sqrt M$ by adding only $o(d)$ such marks. **The original problem stays open.** A sublinear loss is compatible with its target, and general extensions have no prescribed coset.

## What changes in the binary case

For $q=2^k$, let $U$ be any additive subgroup of order $q$, with nonzero part $U^*$. Write $r(z)$ for the number of ordered representations $x=zy$ with $x,y\in U^*$ and $B=\sum_{z\ne0,1}(r(z)-1)_+$.

| Claim | Scope | Where to check |
| --- | --- | --- |
| At least $q^{1+\varepsilon}$ missing nonzero quotients, in fact $B\ge42q^{1+\varepsilon}$ | Absolute existential exponent, all sufficiently large $k$ | Written proof in §§2, 3, 5–7. The incidence estimates in §4 are unnecessary for this claim. |
| $B\le42m^2$ after deleting $m$ elements to obtain quotient multiplicities at most two off the identity and product multiplicities at most four | Every finite field of characteristic two. Integer Sidon sets in a period meet both hypotheses. | [Lean proof](formal/Deletion.lean) of §5 and [transfer](formal/Missing.lean) from the written lower bound. |
| A loss of at least $q^{1/2+\varepsilon/2}$ within one period | Includes ordinary integer differences and sums | [Integer labels](formal/Labels.lean), then [the conditional implication](formal/Audit.lean) |
| The deficit persists beyond one period | Arbitrary periodic sets with a one-period deficit much larger than $\sqrt q$ and smaller than order $q$ | First two pages. [Variance](formal/Variance.lean) and [endpoint bounds](formal/Endpoints.lean) in Lean, limiting argument in the article. |
| $D(V)+qm\gg q^{1+1/8000}$ with $D(V)$ counting ordered collisions of distinct representations of a nonidentity quotient | Any retained set $V\subseteq U^*$, $m=|U^*\setminus V|$ | Separate written estimate, §4. The explicit exponent here does not apply to $B$. |

## Prior results

[Cinna Davis](https://itsdavis.com/solved-conjectures/results/binary-sidon-spaces/proof/) proved nonexistence of exact binary Sidon spaces at half dimension for $k\ge4$. His [earlier argument](https://github.com/1337isnot1337/solved-conjectures/issues/1589#issuecomment-7638148712) already uses Fourier divisibility, energy and reciprocal lines. Davis and collaborators also have a [stronger full-period gap for proper translates outside the subfield-line case](https://github.com/1337isnot1337/solved-conjectures/blob/f70972366e872b6f63fe64f10b3e7ded2d3a3900/research/erdos-44-sidon-extension/affine-subspace.md). The five-mark obstruction comes from [EPAD round 3](https://erdosproblemaday.com/day/44-sidon-density-completion). Our contributions center on the power bound for the excess, its stability under deletions, and the window estimates relative to $\sqrt M$. See §§1 and 8 for precise comparisons. A [companion paper on lower bounds](https://github.com/Javilop/erdos-44-sidon-prefixes/tree/851fc085f8aba4652093a2e957993fea0d722a44) uses different constructions.

## Reproduce

From the repository root with Python 3.10 or later, Poppler and either Tectonic or pdfLaTeX, run

```sh
sha256sum --check SHA256SUMS
bash checks/check.sh
bash checks/build.sh
```

With Lean 4.36.0, Git and the pinned Mathlib dependencies, run

```sh
cd formal
lake exe cache get $(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' *.lean | sort -u)
bash ci/check.sh
```

The Lean audit checks 66 axiom reports, six independently stated interfaces, 24 altered targets and a fresh kernel replay. The computations test finite cases. The full asymptotic results and the affine-space estimates require review of the written proof.

Javi Lopez directed the project. OpenAI Codex (GPT-6) developed and wrote the mathematical arguments, Lean proofs, checks and text. No independent human review is claimed. Code is under [MIT](LICENSE). The article, explanatory notes and applicable data are under [CC BY 4.0](LICENSE-DATA).

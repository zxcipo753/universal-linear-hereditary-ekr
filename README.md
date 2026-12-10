# A universal linear threshold for hereditary Erdős–Ko–Rado theorems

Qian Peng and Peiwei Wu · 10 December 2026

[![Zenodo concept DOI](https://img.shields.io/badge/Zenodo-10.5281%2Fzenodo.25009317-blue)](https://doi.org/10.5281/zenodo.25009317)

[Manuscript (PDF)](paper/universal_linear_hereditary_ekr.pdf) · [LaTeX source](paper/universal_linear_hereditary_ekr.tex) · [Lean 4 formalization](lean/) · [Exact verifier](scripts/verify_hereditary_ekr.py) · [Verification results](verification/verification_summary.json)

Let $\mathcal D$ be a finite hereditary family of nonempty support, let $\mu$ be its minimum facet size, and let $\mathcal F$ be the union of its levels with ranks in a finite nonempty set $J$ of positive integers. Write $r=\max J$, let $\Delta=\max_x|\mathcal F_x|$ be the size of a largest star, and let $\mathrm{div}(\mathcal I)$ be the minimum number of members of $\mathcal I$ outside a single star.

## Results

- If $\mu\ge(2+\sqrt2)r$, every largest intersecting subfamily of $\mathcal F$ is a full star of size $\Delta$. The graph specialization applies to families of independent sets, with $\mu$ the smallest size of a maximal independent set. The conjectured single-level boundary is $2r$.
- If $r\ge2$ and $\mu\ge cr$ for fixed $c>2+\sqrt2$, the deficit $\Delta-|\mathcal I|$ is at least $k(c)\,\mathrm{div}(\mathcal I)$, where $k(c)=(2c-3)(c^2-4c+2)/(3(c-1)^2)$. For covering number at least two the deficit is at least $k(c)/(1+k(c))$ times $\sum_{j\in J}\binom{\mu-r-1}{j-1}$. At $c=7/2$ the respective coefficients are $4/75$ and $4/79$. The finite-rank estimate (3.2) also gives strictness at the limiting ratio.
- For the full truncation $J=[r]$, $r\ge2$, the strict threshold is $\mu\ge r+2$. A simplex with $\mu=r+1$ exhibits a non-star tie.
- Proposition 4.1 gives examples where off-star members outnumber the omissions at the competitor’s unique highest-degree point. Propositions 4.2–4.3 give a triple-collision bound, its exact simplex count, and a deletion estimate from the variance of a Boolean derivative. On a cycle of five $2r$-point facets, an explicit partition into $2\binom{2r-1}{r-1}$ classes of disjoint faces gives the exact Lovász number for every $r\ge2$.

The proof adds one rank above the selected levels, retaining there exactly the faces containing a member of the competitor. Applying the full-downset theorem once selects a single center across all ranks in $J$. Two incidence counts compare off-star extensions with omitted faces through the center that have disjoint witnesses. [Ellis–Filmus–Friedgut](https://arxiv.org/abs/2609.28404)

On a single level, Yongjiang Wu proved the size bound and strictness for every $r\ge1$ under $\mu\ge3r$, a sharper sufficient threshold than $(2+\sqrt2)r$. His Theorem 1.2 and Corollary 1.3 cover Borg’s single-level Conjecture 1.7 and the Holroyd–Talbot graph conjecture in this range. Wu combines a weighted spectral inequality with cross-intersection probability estimates on links and deletions. Here the common-center argument treats the ordinary-intersection case of Borg’s selected-level Conjecture 2.6 and gives the explicit diversity and Hilton–Milner type deficits above. [Wu (December 1, 2026)](https://wyj-math.pages.dev/papers/67251fe3-7f00-4542-85a3-03e167a1eea5) · [Borg (2009)](https://doi.org/10.1112/jlms/jdn062)

Kupavskii’s single-level result also treats $t$-intersection and gives stability under a larger facet-size hypothesis. Hurlbert surveys the graph problem. LaPierre’s full-downset examples have a strict Lovász-theta gap even under Schrijver’s strengthening. Proposition 5.1 gives exact equality on the middle level of the five-facet cycle. The full-downset inertia conjecture and the general noncommuting projection-packing bound on prescribed levels remain open. [Kupavskii](https://arxiv.org/abs/2311.02246) · [Hurlbert (2026)](https://doi.org/10.1007/978-3-032-18810-6_10) · [LaPierre (2026)](https://hexagonmath.org/2612.00756v1)

## Lean 4 formalization

All eleven numbered results have machine-checked proofs in Lean 4.35 with Mathlib. The formal statements cover the full parameter ranges in the paper, including positivity of the finite-rank coefficient at the limiting threshold. The audit module checks the exported proofs against their formal specifications by definitional equality. The replay script checks their dependencies against Lean’s standard axioms and supports independent kernel replay. [Formal statements](lean/HereditaryEKR/SpecGate.lean) · [Statement checks](lean/HereditaryEKR/Audit.lean) · [Module guide and replay instructions](lean/README.md)

## Build and verify

From the repository root, use Tectonic, Python 3.8 or later, and Lean 4.35 (`lean/lean-toolchain`).

```sh
SOURCE_DATE_EPOCH=1796860800 tectonic paper/universal_linear_hereditary_ekr.tex
OMP_NUM_THREADS=1 PYTHONHASHSEED=17 python3 scripts/verify_hereditary_ekr.py
(cd lean && python3 check_lean.py --fresh)
shasum -a 256 -c SHA256SUMS.txt
```

The PDF in the manifest was built with Tectonic 0.17.0 and its cached TeX bundle. Different TeX bundles can produce different PDF hashes. To compare Python verifier output across hash seeds, run

```sh
snapshot=$(mktemp)
cp verification/verification_summary.json "$snapshot"
OMP_NUM_THREADS=1 PYTHONHASHSEED=913 python3 scripts/verify_hereditary_ekr.py
cmp "$snapshot" verification/verification_summary.json
rm "$snapshot"
```

The Python verifier checks scalar certificates with rational and integer arithmetic and tests finite instances, including the five-facet coloring for ranks two through eight.

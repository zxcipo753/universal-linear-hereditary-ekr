# A universal linear threshold for hereditary Erdős–Ko–Rado theorems

Qian Peng and Peiwei Wu · 9 December 2026

[Manuscript (PDF)](paper/universal_linear_hereditary_ekr.pdf) · [LaTeX source](paper/universal_linear_hereditary_ekr.tex) · [Exact verifier](scripts/verify_hereditary_ekr.py) · [Verification results](verification/verification_summary.json)

Let $\mathcal D$ be a finite hereditary family of nonempty support, let $\mu$ be its minimum facet size, and let $\mathcal F$ be the union of its levels with ranks in a nonempty set $J$ of positive integers. Write $r=\max J$, let $\Delta=\max_x|\mathcal F_x|$ be the size of a largest star, and let $\mathrm{div}(\mathcal I)$ be the minimum number of members of $\mathcal I$ outside a single star.

## Results

- If $\mu\ge(2+\sqrt2)r$, every largest intersecting subfamily of $\mathcal F$ is a full star of size $\Delta$. The graph specialization applies to families of independent sets, with $\mu$ the smallest size of a maximal independent set. The conjectured single-level boundary is $2r$.
- If $r\ge2$ and $\mu\ge cr$ for fixed $c>2+\sqrt2$, the deficit $\Delta-|\mathcal I|$ is at least $k(c)\,\mathrm{div}(\mathcal I)$, where $k(c)=(2c-3)(c^2-4c+2)/(3(c-1)^2)$. For covering number at least two the deficit is at least $k(c)/(1+k(c))$ times $\sum_{j\in J}\binom{\mu-r-1}{j-1}$. At $c=7/2$ the respective coefficients are $4/75$ and $4/79$. The finite-rank estimate in the paper also gives strictness at the limiting ratio.
- For the full truncation $J=[r]$, $r\ge2$, the strict threshold is $\mu\ge r+2$. A simplex with $\mu=r+1$ exhibits a non-star tie.
- A petal construction shows why the highest-degree point of the competitor can fail a local charging bound. On a cycle of five $2r$-point facets, an explicit partition into $2\binom{2r-1}{r-1}$ classes of disjoint faces gives the exact Lovász number for every $r\ge2$.

The proof adds a rank above the selected levels, retaining there exactly the supersets of members of the competitor. The full-downset theorem selects a center. Two incidence counts compare extensions on the side avoiding that center with faces through it that have disjoint witnesses. The paper includes the required full-downset proof and treats the scalar Fourier discounts separately. General $t$-intersection for $t\ge2$ and noncommuting projection packings on an arbitrary level remain open here.

Borg's single-level and selected-level formulations are Conjectures 1.7 and 2.6, respectively. Kupavskii's Theorem 1 gives a sufficient $O(r\log(2r))$ single-level bound for ordinary intersection and also treats $t$-intersection. [Borg (2009)](https://doi.org/10.1112/jlms/jdn062) · [Kupavskii](https://arxiv.org/abs/2311.02246) · [Ellis–Filmus–Friedgut](https://arxiv.org/abs/2609.28404)

## Build and verify

From the repository root, use Tectonic and Python 3.8 or later.

```sh
SOURCE_DATE_EPOCH=1796774400 tectonic paper/universal_linear_hereditary_ekr.tex
OMP_NUM_THREADS=1 PYTHONHASHSEED=17 python3 scripts/verify_hereditary_ekr.py
shasum -a 256 -c SHA256SUMS.txt
```

The PDF in the manifest was built with Tectonic 0.17.0 and its cached TeX bundle. Different TeX bundles can produce different PDF hashes. To compare verifier output across hash seeds, run

```sh
snapshot=$(mktemp)
cp verification/verification_summary.json "$snapshot"
OMP_NUM_THREADS=1 PYTHONHASHSEED=913 python3 scripts/verify_hereditary_ekr.py
cmp "$snapshot" verification/verification_summary.json
rm "$snapshot"
```

The verifier uses standard-library rational and integer arithmetic. Polynomial identities certify the scalar comparisons for unrestricted parameters. Finite checks include every odd Boolean sign on up to five coordinates, all downsets on up to four coordinates against every monotone self-dual sign there, sampled pure and non-pure complexes, exhaustive rank-two examples, exact Walsh transforms, and the actual color classes for ranks two through eight. The all-ranks combinatorial proofs are in the manuscript.

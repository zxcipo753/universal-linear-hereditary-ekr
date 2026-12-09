# HereditaryEKR — Lean 4 Formalization

Complete, pure-kernel Lean 4 (`leanprover/lean4:v4.35.0`) formalization of all eleven numbered results in *A universal linear threshold for hereditary Erdős–Ko–Rado theorems* (Qian Peng and Peiwei Wu).

## Module map

| Module | Paper coverage |
| --- | --- |
| `HereditaryEKR/SpecGate.lean` | Pure-Mathlib definitions and statements of all 11 numbered results |
| `HereditaryEKR/WalshTrace.lean` | Section 2: Walsh character orthogonality, Gram–Schmidt + Bessel trace bound, **Lemma 2.1** & Chvátal's downset theorem |
| `HereditaryEKR/AuxDownset.lean` | Section 3: auxiliary downset, centered self-dual completion, extension counts, **Lemma 3.1** (ratio & binomial), **Lemma 3.2** |
| `HereditaryEKR/MainResults.lean` | **Theorem 1.1**, **Corollary 1.2** (Holroyd–Talbot for `SimpleGraph`), **Corollary 3.3** (sharp `μ ≥ r + 2` truncation + `μ = r + 1` tie), **Corollary 3.4** (Hilton–Milner deficit) |
| `HereditaryEKR/LocalObstruction.lean` | Section 4: petal complex sequence and simplex ratio (**Proposition 4.1**) |
| `HereditaryEKR/BoolCollisions.lean` | Section 4: star level ratio, singleton/triple collisions & exact simplex formula (**Proposition 4.2**); Boolean derivative variance, deletion bound, cosine-chord `1/4` cutoff & `Maj_3` sharpness (**Proposition 4.3**) |
| `HereditaryEKR/FiveCycle.lean` | Section 5: explicit `2 C(2r - 1, r - 1)`-coloring of the 5-facet cycle complement and Lovász number equality `α(G) = ϑ(G) = max_x |D_x^r| = 2 C(2r - 1, r - 1)` (**Proposition 5.1**) |
| `HereditaryEKR/MainTheorem.lean` | Top-level assembly (`all_results`) discharging every `SpecGate` target |
| `HereditaryEKR/Audit.lean` | Definitional `rfl` checks (`verified_bundle`, `theorem1_1_rfl`, `corollary1_2_rfl`, `corollary3_3_rfl`, `corollary3_4_rfl`, etc.) |
| `HereditaryEKR.lean` | Root library export barrel |

## Verification

```sh
lake exe cache get
python3 check_lean.py --fresh
```

`check_lean.py` performs six checks:
1. Source hygiene scan (0 `sorry`, `admit`, custom `axiom`, `native_decide`, `sorryAx`, `unsafe`, `@[implemented_by]`, `@[extern]`).
2. `lake --wfail build HereditaryEKR` (0 warnings).
3. `#print axioms` on every exported theorem and `rfl` gate (strictly `[propext, Classical.choice, Quot.sound]`).
4. `leanexport` NDJSON proof-closure export and stream audit.
5. Independent replay with `leanchecker --from-export`, `leanchecker-paranoid --from-export`, and `lake env leanchecker --fresh HereditaryEKR.Audit`.
6. Independent Rust kernel replay with `nanoda_bin` (`unpermitted_axiom_hard_error: true`, standard 3 axioms only).

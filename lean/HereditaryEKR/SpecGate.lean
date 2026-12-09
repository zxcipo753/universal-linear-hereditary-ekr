module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

/-!
# Spec-Gate for *A universal linear threshold for hereditary Erdős–Ko–Rado theorems*

This module defines all mathematical objects and states every theorem, lemma,
corollary, and proposition of the paper directly on standard Mathlib types
(`Finset`, `SimpleGraph`, `SimpleGraph.IsIndepSet`, `SimpleGraph.indepNum`,
`Nat.choose`, `Real.sqrt`, `Filter.Tendsto`), with zero internal proof
dependencies.
-/

namespace HereditaryEKR.SpecGate

open scoped BigOperators
open Filter Topology

universe u

/-! ## Core definitions for hereditary families -/

/-- A finite family `D` of finite sets is hereditary (a downset) if it is closed
under taking subsets. -/
def IsHereditary {V : Type u} [DecidableEq V] (D : Finset (Finset V)) : Prop :=
  ∀ ⦃A B : Finset V⦄, B ∈ D → A ⊆ B → A ∈ D

/-- The support (ground set) `⋃ D` of a finite family `D`. -/
def support {V : Type u} [DecidableEq V] (D : Finset (Finset V)) : Finset V :=
  D.biUnion id

/-- A facet of `D` is an inclusion-maximal member of `D`. -/
def IsFacet {V : Type u} [DecidableEq V] (D : Finset (Finset V)) (F : Finset V) : Prop :=
  F ∈ D ∧ ∀ A ∈ D, F ⊆ A → A = F

/-- Every facet of `D` has cardinality at least `μ`. -/
def MinFacetGe {V : Type u} [DecidableEq V] (D : Finset (Finset V)) (μ : ℕ) : Prop :=
  ∀ F : Finset V, IsFacet D F → μ ≤ F.card

/-- The minimum facet size `μ(D)` of a family `D` equals `μ`. -/
def MinFacetEq {V : Type u} [DecidableEq V] (D : Finset (Finset V)) (μ : ℕ) : Prop :=
  MinFacetGe D μ ∧ ∃ F : Finset V, IsFacet D F ∧ F.card = μ

/-- The `j`-th level `D^j = {A ∈ D : |A| = j}`. -/
def level {V : Type u} [DecidableEq V] (D : Finset (Finset V)) (j : ℕ) : Finset (Finset V) :=
  D.filter (fun A => A.card = j)

/-- The full truncation `D_{≤ r} = {A ∈ D : |A| ≤ r}`. -/
def truncation {V : Type u} [DecidableEq V] (D : Finset (Finset V)) (r : ℕ) : Finset (Finset V) :=
  D.filter (fun A => A.card ≤ r)

/-- The union of levels `F = ⋃_{j ∈ J} D^j`. -/
def unionLevels {V : Type u} [DecidableEq V] (D : Finset (Finset V)) (J : Finset ℕ) :
    Finset (Finset V) :=
  D.filter (fun A => A.card ∈ J)

/-- The star `F_x = {A ∈ F : x ∈ A}` centered at `x`. -/
def starAt {V : Type u} [DecidableEq V] (F : Finset (Finset V)) (x : V) : Finset (Finset V) :=
  F.filter (fun A => x ∈ A)

/-- The maximum star size `Δ = max_{x ∈ V₀} |F_x|`. -/
def maxStarSize {V : Type u} [DecidableEq V] (V₀ : Finset V) (F : Finset (Finset V)) : ℕ :=
  V₀.sup (fun x => (starAt F x).card)

/-- A family `I` is intersecting if `A ∩ B ≠ ∅` for all `A, B ∈ I` (including `A = B`). -/
def IsIntersecting {V : Type u} [DecidableEq V] (I : Finset (Finset V)) : Prop :=
  ∀ A ∈ I, ∀ B ∈ I, (A ∩ B).Nonempty

/-- The diversity `div(I) = min_{x ∈ V₀} |I \ I_x|`. -/
noncomputable def diversity {V : Type u} [DecidableEq V]
    (V₀ : Finset V) (I : Finset (Finset V)) : ℕ :=
  sInf {m : ℕ | ∃ x ∈ V₀, m = (I \ starAt I x).card}

/-- Covering number at least two for a nonempty family: no single vertex meets every member. -/
def HasCoveringNumGeTwo {V : Type u} [DecidableEq V] (I : Finset (Finset V)) : Prop :=
  I.Nonempty ∧ ∀ x : V, ∃ W ∈ I, x ∉ W

/-- A valid rank selection: `J` is a nonempty finite set of positive integers with `max J = r`. -/
def IsRankSet (J : Finset ℕ) (r : ℕ) : Prop :=
  J.Nonempty ∧ (∀ j ∈ J, 1 ≤ j) ∧ r ∈ J ∧ ∀ j ∈ J, j ≤ r

/-! ## Threshold constant and stability parameters -/

/-- The universal threshold constant `c_⋆ = 2 + √2`. -/
noncomputable def cStar : ℝ := 2 + Real.sqrt 2

/-- The uniform diversity stability coefficient
`k(c) = (2c - 3)(c^2 - 4c + 2) / (3(c - 1)^2)`. -/
noncomputable def kCoeff (c : ℝ) : ℝ :=
  (2 * c - 3) * (c ^ 2 - 4 * c + 2) / (3 * (c - 1) ^ 2)

/-- Parameter `p_0 = r / (μ - r)` of Lemma 3.1. -/
noncomputable def p0 (μ r : ℕ) : ℝ :=
  (r : ℝ) / ((μ : ℝ) - (r : ℝ))

/-- Parameter `u = (r - 1) / (μ - 2r + 1)` of Lemma 3.1. -/
noncomputable def uParam (μ r : ℕ) : ℝ :=
  ((r : ℝ) - 1) / ((μ : ℝ) - 2 * (r : ℝ) + 1)

/-- Parameter `e = (μ - r - 1) / (r + 1)` of Lemma 3.1. -/
noncomputable def eParam (μ r : ℕ) : ℝ :=
  ((μ : ℝ) - (r : ℝ) - 1) / ((r : ℝ) + 1)

/-- `A_J = ∑_{j ∈ J} p_0^{r - j}`. -/
noncomputable def AJ (J : Finset ℕ) (μ r : ℕ) : ℝ :=
  ∑ j ∈ J, (p0 μ r) ^ (r - j)

/-- `V_J = ∑_{1 ≤ j ≤ r, j ∉ J} u^{r - j}`. -/
noncomputable def VJ (J : Finset ℕ) (μ r : ℕ) : ℝ :=
  ∑ j ∈ (Finset.Icc 1 r).filter (fun j => j ∉ J), (uParam μ r) ^ (r - j)

/-- Finite-rank stability coefficient `(e / A_J - V_J) / (1 + V_J)` of Eq. (3.2). -/
noncomputable def finiteGateCoeff (J : Finset ℕ) (μ r : ℕ) : ℝ :=
  (eParam μ r / AJ J μ r - VJ J μ r) / (1 + VJ J μ r)

/-- Sharper binomial parameter `A_J' = ∑_{j ∈ J} C(μ - 1, j) / C(μ - 1, r)`. -/
noncomputable def AJBinom (J : Finset ℕ) (μ r : ℕ) : ℝ :=
  ∑ j ∈ J, (Nat.choose (μ - 1) j : ℝ) / (Nat.choose (μ - 1) r : ℝ)

/-- Sharper binomial parameter `V_J' = ∑_{1 ≤ j ≤ r, j ∉ J} C(μ - r - 1, j - 1) / C(μ - r - 1, r - 1)`. -/
noncomputable def VJBinom (J : Finset ℕ) (μ r : ℕ) : ℝ :=
  ∑ j ∈ (Finset.Icc 1 r).filter (fun j => j ∉ J),
    (Nat.choose (μ - r - 1) (j - 1) : ℝ) / (Nat.choose (μ - r - 1) (r - 1) : ℝ)

/-- Auxiliary downset `L = D_{≤ r} ∪ {A ∈ D^{r+1} : ∃ I₀ ∈ I, I₀ ⊆ A}` of Lemma 3.1. -/
def auxDownset {V : Type u} [DecidableEq V]
    (D I : Finset (Finset V)) (r : ℕ) : Finset (Finset V) :=
  truncation D r ∪ (level D (r + 1)).filter (fun A => ∃ W ∈ I, W ⊆ A)

/-! ## Walsh–Fourier definitions on the Boolean cube `2^V` -/

/-- An upset (upward-closed family) on `2^V`. -/
def IsUpset {V : Type u} [DecidableEq V] (U : Finset (Finset V)) : Prop :=
  ∀ ⦃A B : Finset V⦄, A ∈ U → A ⊆ B → B ∈ U

/-- A self-dual family on `2^V`: contains exactly one of `A` and `Aᶜ` for every `A`. -/
def IsSelfDual {V : Type u} [Fintype V] [DecidableEq V] (U : Finset (Finset V)) : Prop :=
  ∀ A : Finset V, A ∈ U ↔ Aᶜ ∉ U

/-- Sign function `h = 2 · 1_U - 1`. -/
def signOf {V : Type u} [DecidableEq V] (U : Finset (Finset V)) (A : Finset V) : ℝ :=
  if A ∈ U then 1 else -1

/-- Walsh character `χ_T(A) = (-1)^{|T ∩ A|}`. -/
def walshChar {V : Type u} [DecidableEq V] (T A : Finset V) : ℝ :=
  (-1 : ℝ) ^ (T ∩ A).card

/-- Fourier–Walsh coefficient `ĥ(T) = 2^{-|V|} ∑_A h(A) χ_T(A)`. -/
noncomputable def walshCoeff {V : Type u} [Fintype V] [DecidableEq V]
    (h : Finset V → ℝ) (T : Finset V) : ℝ :=
  ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) * ∑ A : Finset V, h A * walshChar T A

/-- Collision count `N_L(T) = |{A ∈ L : A Δ T ∈ L}|`. -/
def collisionCount {V : Type u} [DecidableEq V]
    (L : Finset (Finset V)) (T : Finset V) : ℕ :=
  (L.filter (fun A => symmDiff A T ∈ L)).card

/-- Centered self-dual upset constructed in Lemma 3.1 at point `x` from `B = I \ I_x`. -/
def centeredUpset {V : Type u} [Fintype V] [DecidableEq V]
    (B : Finset (Finset V)) (x : V) : Finset (Finset V) :=
  Finset.univ.filter (fun A : Finset V =>
    if x ∈ A then ∀ W ∈ B, (A ∩ W).Nonempty else ∃ W ∈ B, W ⊆ A)

/-! ## Independent-set family of a `SimpleGraph` -/

/-- The hereditary family of all finite independent sets of a finite `SimpleGraph`. -/
def indepFamily {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  Finset.univ.filter (fun A : Finset V => G.IsIndepSet (A : Set V))

/-! ## Disjointness graph, Lovász number, and the 5-facet cycle -/

/-- The disjointness graph on a family `F` of nonempty sets: `A ~ B ↔ Disjoint A B`. -/
def disjointnessGraph {V : Type u} [DecidableEq V]
    (F : Finset (Finset V)) (hne : ∀ A ∈ F, A.Nonempty) :
    SimpleGraph {A : Finset V // A ∈ F} where
  Adj A B := Disjoint A.1 B.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun A h => by
    have hA : A.1.Nonempty := hne A.1 A.2
    obtain ⟨x, hx⟩ := hA
    exact Finset.disjoint_left.mp h hx hx⟩

/-- A unit-trace Gram representation of `G` in `ℝ^N`: `∑_A ‖v_A‖² = 1` and `⟨v_A, v_B⟩ = 0`
on every edge `A ~ B` of `G`. -/
def GramRep {α : Type*} [Fintype α] (G : SimpleGraph α) (N : ℕ)
    (v : α → Fin N → ℝ) : Prop :=
  (∑ A : α, ∑ t : Fin N, (v A t) ^ 2 = 1) ∧
    ∀ A B : α, G.Adj A B → ∑ t : Fin N, v A t * v B t = 0

/-- Objective value `‖∑_A v_A‖²` in the Gram formulation of the Lovász number. -/
def gramObjective {α : Type*} [Fintype α] {N : ℕ} (v : α → Fin N → ℝ) : ℝ :=
  ∑ t : Fin N, (∑ A : α, v A t) ^ 2

/-- The Lovász number `ϑ(G)` in the Gram formulation:
`sup {‖∑_A v_A‖² : ∑_A ‖v_A‖² = 1, ⟨v_A, v_B⟩ = 0 on edges}`. -/
noncomputable def lovaszTheta {α : Type*} [Fintype α] (G : SimpleGraph α) : ℝ :=
  sSup {val : ℝ | ∃ (N : ℕ) (v : α → Fin N → ℝ), GramRep G N v ∧ val = gramObjective v}

/-- Ground vertex set of the 5-facet cycle at rank `r`:
5 shared vertices `x_0, ..., x_4` and `5 × (2r - 2)` private vertices `Y_0, ..., Y_4`. -/
abbrev CycleVertex (r : ℕ) : Type :=
  Fin 5 ⊕ (Fin 5 × Fin (2 * r - 2))

/-- The `i`-th facet `F_i = {x_i, x_{i+1}} ∪ Y_i` of the 5-facet cycle (`|F_i| = 2r`). -/
def cycleFacet (r : ℕ) (i : Fin 5) : Finset (CycleVertex r) :=
  {Sum.inl i, Sum.inl (i + 1)} ∪
    Finset.univ.image (fun t : Fin (2 * r - 2) => Sum.inr (i, t))

/-- The hereditary complex generated by the five `2r`-element facets `F_0, ..., F_4`. -/
def cycleComplex (r : ℕ) : Finset (Finset (CycleVertex r)) :=
  Finset.univ.biUnion (fun i : Fin 5 => (cycleFacet r i).powerset)

/-! ## Basic Spec-Gate bridge lemmas -/

/-- `unionLevels D J` is definitionally equivalent to `J.biUnion (level D)`. -/
theorem unionLevels_eq_biUnion {V : Type u} [DecidableEq V]
    (D : Finset (Finset V)) (J : Finset ℕ) :
    unionLevels D J = J.biUnion (level D) := by
  ext A
  simp [unionLevels, level, and_comm]

/-- Independent sets of any finite `SimpleGraph` form a hereditary family whose
facets are precisely the maximal independent sets of `G`. -/
theorem indepFamily_isHereditary {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsHereditary (indepFamily G) := by
  intro A B hB hAB
  simp only [indepFamily, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
  exact hB.mono (Finset.coe_subset.mpr hAB)

theorem indepFamily_isFacet_iff {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) :
    IsFacet (indepFamily G) F ↔ Maximal G.IsIndepSet (F : Set V) := by
  constructor
  · rintro ⟨hF, hmax⟩
    simp only [indepFamily, Finset.mem_filter, Finset.mem_univ, true_and] at hF
    refine ⟨hF, fun t ht hFt => ?_⟩
    classical
    let tFin : Finset V := t.toFinset
    have ht_eq : (tFin : Set V) = t := Set.coe_toFinset t
    have ht_mem : tFin ∈ indepFamily G := by
      simp only [indepFamily, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [ht_eq]
    have hsub : F ⊆ tFin := by
      intro x hx
      exact Set.mem_toFinset.mpr (hFt hx)
    have heq : tFin = F := hmax tFin ht_mem hsub
    rw [← ht_eq, heq]
  · rintro ⟨hF, hmax⟩
    refine ⟨?_, fun A hA hFA => ?_⟩
    · simp [indepFamily, hF]
    · simp only [indepFamily, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      have hsub : (A : Set V) ⊆ (F : Set V) := hmax hA (Finset.coe_subset.mpr hFA)
      exact Finset.Subset.antisymm (Finset.coe_subset.mp hsub) hFA

/-! ## Spec-Gate theorem statements (all numbered results of the paper) -/

/-- **Lemma 2.1** (Downset trace inequality & Chvátal's downset bound):
For every self-dual upset `U` on `2^V` with `h = 2·1_U - 1` and every downset `L`,
`|U ∩ L| ≤ (1/2) ∑_T N_L(T) ĥ(T)² ≤ max_i |L_i|`.
Consequently, every intersecting subfamily of `L` has size at most `max_i |L_i|`. -/
def Lemma2_1_TraceStmt : Prop :=
  (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (U L : Finset (Finset V)),
    IsUpset U → IsSelfDual U → IsHereditary L →
    ((U ∩ L).card : ℝ) ≤
      (1 / 2 : ℝ) * ∑ T : Finset V,
        (collisionCount L T : ℝ) * (walshCoeff (signOf U) T) ^ 2 ∧
    (1 / 2 : ℝ) * ∑ T : Finset V,
        (collisionCount L T : ℝ) * (walshCoeff (signOf U) T) ^ 2 ≤
      (maxStarSize Finset.univ L : ℝ)) ∧
  (∀ {V : Type u} [DecidableEq V]
    (L I : Finset (Finset V)),
    IsHereditary L → I ⊆ L → IsIntersecting I →
    I.card ≤ maxStarSize (support L) L)

/-- **Lemma 3.1** (Auxiliary rank and extension balance, including the binomial refinement):
For `r ≥ 2`, `μ ≥ 2r`, `L = auxDownset D I r`, and any `x ∈ support D` maximizing `|L_x|`,
`|F_x| - |I| ≥ finiteGateCoeff J μ r * |I \ I_x|` and the sharper binomial bound hold. -/
def Lemma3_1_GateStmt : Prop :=
  ∀ {V : Type u} [DecidableEq V]
    (D I : Finset (Finset V)) (J : Finset ℕ) (μ r : ℕ),
    IsHereditary D → (support D).Nonempty → MinFacetGe D μ →
    IsRankSet J r → 2 ≤ r → 2 * r ≤ μ →
    I ⊆ unionLevels D J → IsIntersecting I →
    ∀ x ∈ support D,
      (starAt (auxDownset D I r) x).card = maxStarSize (support D) (auxDownset D I r) →
      let F := unionLevels D J
      let B := (I \ starAt I x).card
      ((starAt F x).card : ℝ) - (I.card : ℝ) ≥ finiteGateCoeff J μ r * (B : ℝ) ∧
      ((starAt F x).card : ℝ) - (I.card : ℝ) ≥
        ((eParam μ r / AJBinom J μ r - VJBinom J μ r) / (1 + VJBinom J μ r)) * (B : ℝ)

/-- **Lemma 3.2** (Discount bound):
For `c ≥ 2 + √2`, `r ≥ 2`, `μ ≥ cr`, and any valid rank set `J` with `max J = r`,
`A_J V_J / e < 1 / ((c - 1)(c - 3)) ≤ 1` and `finiteGateCoeff J μ r ≥ kCoeff c`
(strictly `> kCoeff c`, hence strictly `> 0` even at `c = 2 + √2`). -/
def Lemma3_2_DiscountStmt : Prop :=
  ∀ (J : Finset ℕ) (μ r : ℕ) (c : ℝ),
    IsRankSet J r → 2 ≤ r → cStar ≤ c → c * (r : ℝ) ≤ (μ : ℝ) →
    AJ J μ r * VJ J μ r / eParam μ r < 1 / ((c - 1) * (c - 3)) ∧
    1 / ((c - 1) * (c - 3)) ≤ (1 : ℝ) ∧
    kCoeff c < finiteGateCoeff J μ r

/-- **Theorem 1.1** (Universal linear hereditary Erdős–Ko–Rado theorem):
If `μ ≥ (2 + √2) r` on a finite hereditary family `D` of nonempty support, then for any
union of positive levels `F = ⋃_{j ∈ J} D^j` with `r = max J` and every intersecting `I ⊆ F`:
1. `|I| ≤ Δ`, with equality iff `I` is a full star `F_x` of size `Δ`;
2. For `r ≥ 2`, there is a center `x ∈ support D` with
   `Δ - |I| ≥ finiteGateCoeff J μ r * |I \ I_x|` and `0 < finiteGateCoeff J μ r`;
3. For `r ≥ 2`, `c > 2 + √2`, `μ ≥ cr`, there is a center `x ∈ support D` with
   `Δ - |I| ≥ k(c) * |I \ I_x| ≥ k(c) * div(I)` (and `k(7/2) = 4/75`). -/
def Theorem1_1_MainStmt : Prop :=
  (∀ {V : Type u} [DecidableEq V]
    (D I : Finset (Finset V)) (J : Finset ℕ) (μ r : ℕ),
    IsHereditary D → (support D).Nonempty → MinFacetGe D μ →
    IsRankSet J r → cStar * (r : ℝ) ≤ (μ : ℝ) →
    I ⊆ unionLevels D J → IsIntersecting I →
    let F := unionLevels D J
    let Δ := maxStarSize (support D) F
    I.card ≤ Δ ∧
    (I.card = Δ ↔ ∃ x ∈ support D, I = starAt F x ∧ (starAt F x).card = Δ)) ∧
  (∀ {V : Type u} [DecidableEq V]
    (D I : Finset (Finset V)) (J : Finset ℕ) (μ r : ℕ),
    IsHereditary D → (support D).Nonempty → MinFacetGe D μ →
    IsRankSet J r → 2 ≤ r → cStar * (r : ℝ) ≤ (μ : ℝ) →
    I ⊆ unionLevels D J → IsIntersecting I →
    let F := unionLevels D J
    let Δ := maxStarSize (support D) F
    0 < finiteGateCoeff J μ r ∧
    ∃ x ∈ support D,
      (Δ : ℝ) - (I.card : ℝ) ≥ finiteGateCoeff J μ r * ((I \ starAt I x).card : ℝ) ∧
      (Δ : ℝ) - (I.card : ℝ) ≥ finiteGateCoeff J μ r * (diversity (support D) I : ℝ)) ∧
  (∀ {V : Type u} [DecidableEq V]
    (D I : Finset (Finset V)) (J : Finset ℕ) (μ r : ℕ) (c : ℝ),
    IsHereditary D → (support D).Nonempty → MinFacetGe D μ →
    IsRankSet J r → 2 ≤ r → cStar < c → c * (r : ℝ) ≤ (μ : ℝ) →
    I ⊆ unionLevels D J → IsIntersecting I →
    let F := unionLevels D J
    let Δ := maxStarSize (support D) F
    0 < kCoeff c ∧
    ∃ x ∈ support D,
      (Δ : ℝ) - (I.card : ℝ) ≥ kCoeff c * ((I \ starAt I x).card : ℝ) ∧
      (Δ : ℝ) - (I.card : ℝ) ≥ kCoeff c * (diversity (support D) I : ℝ)) ∧
  (kCoeff (7 / 2 : ℝ) = 4 / 75)

/-- **Corollary 1.2** (Universal linear Holroyd–Talbot theorem for graphs):
If every maximal independent set of a finite nonempty graph `G` has size at least
`(2 + √2) r`, then both for independent `r`-sets and for any union of levels `J`
with `max J = r`, the largest intersecting families are precisely the largest full
stars, with the same linear diversity stability for `c > 2 + √2`. -/
def Corollary1_2_GraphStmt : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset (Finset V)) (J : Finset ℕ) (μ r : ℕ),
    (∀ F : Finset V, Maximal G.IsIndepSet (F : Set V) → μ ≤ F.card) →
    IsRankSet J r → cStar * (r : ℝ) ≤ (μ : ℝ) →
    let F := unionLevels (indepFamily G) J
    let Δ := maxStarSize Finset.univ F
    I ⊆ F → IsIntersecting I →
    I.card ≤ Δ ∧
    (I.card = Δ ↔ ∃ x : V, I = starAt F x ∧ (starAt F x).card = Δ) ∧
    (∀ c : ℝ, 2 ≤ r → cStar < c → c * (r : ℝ) ≤ (μ : ℝ) →
      (Δ : ℝ) - (I.card : ℝ) ≥ kCoeff c * (diversity Finset.univ I : ℝ))

/-- **Corollary 3.3** (Sharp full truncation threshold):
For `r ≥ 2`:
1. If `μ ≥ r + 2`, every largest intersecting subfamily of `D_{≤ r}` is a full star of size `Δ`;
2. Without any lower bound on `μ`, every intersecting subfamily of `D_{≤ r}` has size at most `Δ`;
3. Sharpness at `μ = r + 1`: there exists a hereditary family `D` with `MinFacetEq D (r + 1)`
   and an intersecting subfamily `I ⊆ D_{≤ r}` of size `Δ = 2^r - 1` with empty total
   intersection (hence not a star). -/
def Corollary3_3_TruncationStmt : Prop :=
  (∀ {V : Type u} [DecidableEq V]
    (D I : Finset (Finset V)) (μ r : ℕ),
    IsHereditary D → (support D).Nonempty → MinFacetGe D μ →
    2 ≤ r → r + 2 ≤ μ →
    I ⊆ truncation D r → IsIntersecting I →
    let F := truncation D r
    let Δ := maxStarSize (support D) F
    I.card ≤ Δ ∧
    (I.card = Δ ↔ ∃ x ∈ support D, I = starAt F x ∧ (starAt F x).card = Δ)) ∧
  (∀ {V : Type u} [DecidableEq V]
    (D I : Finset (Finset V)) (r : ℕ),
    IsHereditary D → I ⊆ truncation D r → IsIntersecting I →
    I.card ≤ maxStarSize (support D) (truncation D r)) ∧
  (∀ r : ℕ, 2 ≤ r →
    ∃ (D I : Finset (Finset (Fin (r + 1)))),
      IsHereditary D ∧ (support D).Nonempty ∧ MinFacetEq D (r + 1) ∧
      I ⊆ truncation D r ∧ IsIntersecting I ∧
      I.card = 2 ^ r - 1 ∧
      I.card = maxStarSize (support D) (truncation D r) ∧
      ∀ x : Fin (r + 1), ∃ A ∈ I, x ∉ A)

/-- **Corollary 3.4** (Hilton–Milner type deficit):
If `r ≥ 2`, `μ ≥ c_⋆ r`, and `I` is a nonempty intersecting subfamily of `F = ⋃_{j ∈ J} D^j`
with covering number at least 2, then the deficit `Δ - |I|` is bounded below using both
`finiteGateCoeff` (for all `μ ≥ c_⋆ r`) and `k(c)/(1 + k(c))` (for `c > c_⋆`, `μ ≥ cr`,
giving `4/79` at `c = 7/2`). -/
def Corollary3_4_HiltonMilnerStmt : Prop :=
  (∀ {V : Type u} [DecidableEq V]
    (D I : Finset (Finset V)) (J : Finset ℕ) (μ r : ℕ),
    IsHereditary D → (support D).Nonempty → MinFacetGe D μ →
    IsRankSet J r → 2 ≤ r → cStar * (r : ℝ) ≤ (μ : ℝ) →
    I ⊆ unionLevels D J → IsIntersecting I → HasCoveringNumGeTwo I →
    let F := unionLevels D J
    let Δ := maxStarSize (support D) F
    let κ := finiteGateCoeff J μ r
    0 < κ ∧
    (Δ : ℝ) - (I.card : ℝ) ≥
      (κ / (1 + κ)) * ∑ j ∈ J, (Nat.choose (μ - r - 1) (j - 1) : ℝ)) ∧
  (∀ {V : Type u} [DecidableEq V]
    (D I : Finset (Finset V)) (J : Finset ℕ) (μ r : ℕ) (c : ℝ),
    IsHereditary D → (support D).Nonempty → MinFacetGe D μ →
    IsRankSet J r → 2 ≤ r → cStar < c → c * (r : ℝ) ≤ (μ : ℝ) →
    I ⊆ unionLevels D J → IsIntersecting I → HasCoveringNumGeTwo I →
    let F := unionLevels D J
    let Δ := maxStarSize (support D) F
    (Δ : ℝ) - (I.card : ℝ) ≥
      (kCoeff c / (1 + kCoeff c)) * ∑ j ∈ J, (Nat.choose (μ - r - 1) (j - 1) : ℝ)) ∧
  (kCoeff (7 / 2 : ℝ) / (1 + kCoeff (7 / 2 : ℝ)) = 4 / 79)

/-- **Proposition 4.1** (Local obstruction and simplex disjointness ratio):
1. For every real `c > 2`, there is a sequence of hereditary families `D_r` (with exact
   minimum facet size `⌈cr⌉`), intersecting `r`-uniform subfamilies `I_r ⊆ D_r^r`, and
   vertices `x_r` such that for all sufficiently large `r`: `x_r` has uniquely maximum
   degree in `I_r`, `|I_r \ (I_r)_{x_r}| > |(D_r^r)_{x_r} \ (I_r)_{x_r}|`, and the
   ratio `|I_r \ (I_r)_{x_r}| / |(D_r^r)_{x_r}| → 0` as `r → ∞`.
2. In a single `μ`-point simplex, the fraction of the `x`-star at level `r` disjoint from
   one specified `r`-set avoiding `x` is `C(μ - r - 1, r - 1) / C(μ - 1, r - 1)`. -/
def Proposition4_1_LocalObstructionStmt : Prop :=
  (∀ c : ℝ, 2 < c →
    ∃ (f : ℕ → ℝ),
      Tendsto f atTop (𝓝 0) ∧
      ∃ R₀ : ℕ, ∀ r : ℕ, R₀ ≤ r →
        let μ := Nat.ceil (c * (r : ℝ))
        ∃ (N : ℕ) (D I : Finset (Finset (Fin N))) (x : Fin N),
          IsHereditary D ∧ MinFacetEq D μ ∧
          I ⊆ level D r ∧ IsIntersecting I ∧ x ∈ support D ∧
          (∀ y : Fin N, y ≠ x → (starAt I y).card < (starAt I x).card) ∧
          (starAt (level D r) x \ starAt I x).card < (I \ starAt I x).card ∧
          ((I \ starAt I x).card : ℝ) / ((starAt (level D r) x).card : ℝ) = f r) ∧
  (∀ (μ r : ℕ) (x : Fin μ) (W : Finset (Fin μ)),
    1 ≤ r → W.card = r → x ∉ W →
    let simplex := (Finset.univ : Finset (Fin μ)).powerset
    let xStar := starAt (level simplex r) x
    ((xStar.filter (fun A => Disjoint A W)).card : ℝ) / (xStar.card : ℝ) =
      (Nat.choose (μ - r - 1) (r - 1) : ℝ) / (Nat.choose (μ - 1) (r - 1) : ℝ))

/-- Parameter `γ_k = 1 - (μ - k)(μ - 2k) / ((μ - 1)(μ - 2))` of Proposition 4.2. -/
noncomputable def gammaParam (μ k : ℕ) : ℝ :=
  1 - (((μ : ℝ) - (k : ℝ)) * ((μ : ℝ) - 2 * (k : ℝ))) /
        (((μ : ℝ) - 1) * ((μ : ℝ) - 2))

/-- **Proposition 4.2** (Level ratio, singleton collisions, and sharp triple collision bound):
For `r ≥ 2`, `μ ≥ 2r`, `K = D_{≤ r}`, `S = max_i |K_i|`, `q = (r - 1) / (μ - r + 1)`:
`(1 - q) |K_i| ≤ |D_i^r|`, `N_K({i}) = 2 |K_i|`, and `N_K(T) ≤ 2 γ_r S` for `|T| ≥ 3`.
On a single `μ`-point simplex, for any triple `Q` (`|Q| = 3`),
`N_K(Q) / 2 = ∑_{k=1}^r γ_k C(μ - 1, k - 1)`. -/
def Proposition4_2_CollisionsStmt : Prop :=
  (∀ {V : Type u} [DecidableEq V]
    (D : Finset (Finset V)) (μ r : ℕ),
    IsHereditary D → MinFacetGe D μ → 2 ≤ r → 2 * r ≤ μ →
    let K := truncation D r
    let S := maxStarSize (support D) K
    let q : ℝ := ((r : ℝ) - 1) / ((μ : ℝ) - (r : ℝ) + 1)
    (∀ i : V, (1 - q) * ((starAt K i).card : ℝ) ≤ ((starAt (level D r) i).card : ℝ)) ∧
    (∀ i : V, collisionCount K {i} = 2 * (starAt K i).card) ∧
    (∀ T : Finset V, 3 ≤ T.card →
      (collisionCount K T : ℝ) ≤ 2 * gammaParam μ r * (S : ℝ))) ∧
  (∀ (μ r : ℕ) (Q : Finset (Fin μ)),
    2 ≤ r → 2 * r ≤ μ → Q.card = 3 →
    let K := truncation (Finset.univ : Finset (Fin μ)).powerset r
    (collisionCount K Q : ℝ) / 2 =
      ∑ k ∈ Finset.Icc 1 r, gammaParam μ k * (Nat.choose (μ - 1) (k - 1) : ℝ))

/-- **Proposition 4.3** (Boolean derivative variance, deletion bound, and sharp `1/4` cutoff):
1. For the centered self-dual completion `U` at any `x` with `h = signOf U`, `b = -ĥ({x})`,
   `t = 1 - b²`, `τ = ∑_{|T| ≥ 3} ĥ(T)²`:
   `0 ≤ b ≤ 1`, `τ ≥ b(1 - b) = (b / (1 + b)) t`, and for `r ≥ 2, μ ≥ 2r`,
   `|I \ I_x| ≤ (t - (1 - γ) τ - γ b (1 - b)) S ≤ (1 - b) S`.
2. For any odd Boolean sign function `h : Finset V → {-1, 1}` with `τ < 1/4`, some
   singleton Fourier coefficient has `|ĥ({i})| > 1/2`.
3. Sharpness: majority on `Fin 3` is an odd Boolean sign function with `|ĥ({i})| = 1/2`
   for every `i` and `τ = 1/4`. -/
def Proposition4_3_BooleanStmt : Prop :=
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
    (D I : Finset (Finset V)) (μ r : ℕ) (x : V),
    IsHereditary D → MinFacetGe D μ → 2 ≤ r → 2 * r ≤ μ →
    I ⊆ truncation D r → IsIntersecting I →
    let K := truncation D r
    let S := maxStarSize (support D) K
    let U := centeredUpset (I \ starAt I x) x
    let h := signOf U
    let b := -walshCoeff h {x}
    let t := 1 - b ^ 2
    let τ := ∑ T ∈ (Finset.univ : Finset (Finset V)).filter (fun T => 3 ≤ T.card),
      (walshCoeff h T) ^ 2
    let γ := gammaParam μ r
    0 ≤ b ∧ b ≤ 1 ∧
    b * (1 - b) ≤ τ ∧
    b * (1 - b) = b / (1 + b) * t ∧
    ((I \ starAt I x).card : ℝ) ≤ (t - (1 - γ) * τ - γ * b * (1 - b)) * (S : ℝ) ∧
    (t - (1 - γ) * τ - γ * b * (1 - b)) * (S : ℝ) ≤ (1 - b) * (S : ℝ)) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (h : Finset V → ℝ),
    (∀ A : Finset V, h A = 1 ∨ h A = -1) →
    (∀ A : Finset V, h Aᶜ = -h A) →
    (∑ T ∈ (Finset.univ : Finset (Finset V)).filter (fun T => 3 ≤ T.card),
      (walshCoeff h T) ^ 2) < 1 / 4 →
    ∃ i : V, (1 / 2 : ℝ) < |walshCoeff h {i}|) ∧
  (let h : Finset (Fin 3) → ℝ := fun A => if 2 ≤ A.card then 1 else -1
   (∀ A : Finset (Fin 3), h A = 1 ∨ h A = -1) ∧
   (∀ A : Finset (Fin 3), h Aᶜ = -h A) ∧
   (∀ i : Fin 3, |walshCoeff h {i}| = 1 / 2) ∧
   (∑ T ∈ (Finset.univ : Finset (Finset (Fin 3))).filter (fun T => 3 ≤ T.card),
      (walshCoeff h T) ^ 2) = 1 / 4)

/-- **Proposition 5.1** (Exact Lovász number on the middle level of the 5-facet cycle):
For every `r ≥ 2`, on `D = cycleComplex r`, all facets have size `2r`, and on the
disjointness graph `G` of `D^r`,
`α(G) = ϑ(G) = max_x |D_x^r| = 2 C(2r - 1, r - 1)`. -/
def Proposition5_1_FiveCycleStmt : Prop :=
  ∀ (r : ℕ) (hr : 2 ≤ r),
    let D := cycleComplex r
    let Fr := level D r
    have hne : ∀ A ∈ Fr, A.Nonempty := by
      intro A hA
      have hc : A.card = r := (Finset.mem_filter.mp hA).2
      exact Finset.card_pos.mp (by omega)
    let G := disjointnessGraph Fr hne
    let val := 2 * Nat.choose (2 * r - 1) (r - 1)
    IsHereditary D ∧
    MinFacetEq D (2 * r) ∧
    maxStarSize (support D) Fr = val ∧
    G.indepNum = val ∧
    lovaszTheta G = (val : ℝ)

end HereditaryEKR.SpecGate

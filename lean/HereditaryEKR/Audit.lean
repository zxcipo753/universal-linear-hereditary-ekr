module

public import HereditaryEKR.SpecGate
public import HereditaryEKR.MainTheorem

@[expose] public section

/-!
# Definitional `rfl` Spec-Gate Audit Module

Verifies by kernel `rfl` that every exported theorem in `HereditaryEKR.MainTheorem`
has the exact type stated in the pure-Mathlib module `HereditaryEKR.SpecGate`.
-/

namespace HereditaryEKR.Audit

open HereditaryEKR.SpecGate
open HereditaryEKR.MainTheorem

universe u

theorem verified_bundle : AllResultsStmt.{u} := all_results.{u}

theorem theorem1_1_rfl :
    @Theorem1_1_MainStmt.{u} =
      ((∀ {V : Type u} [DecidableEq V]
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
       (kCoeff (7 / 2 : ℝ) = 4 / 75)) :=
  rfl

theorem corollary1_2_rfl :
    @Corollary1_2_GraphStmt.{u} =
      (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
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
            (Δ : ℝ) - (I.card : ℝ) ≥ kCoeff c * (diversity Finset.univ I : ℝ))) :=
  rfl

theorem corollary3_3_rfl :
    @Corollary3_3_TruncationStmt.{u} =
      ((∀ {V : Type u} [DecidableEq V]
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
            ∀ x : Fin (r + 1), ∃ A ∈ I, x ∉ A)) :=
  rfl

theorem corollary3_4_rfl :
    @Corollary3_4_HiltonMilnerStmt.{u} =
      ((∀ {V : Type u} [DecidableEq V]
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
       (kCoeff (7 / 2 : ℝ) / (1 + kCoeff (7 / 2 : ℝ)) = 4 / 79)) :=
  rfl

theorem lemma2_1_rfl : (@lemma2_1.{u} : Lemma2_1_TraceStmt.{u}) = @lemma2_1.{u} := rfl
theorem lemma3_1_rfl : (@lemma3_1.{u} : Lemma3_1_GateStmt.{u}) = @lemma3_1.{u} := rfl
theorem lemma3_2_rfl : (lemma3_2 : Lemma3_2_DiscountStmt) = lemma3_2 := rfl
theorem proposition4_1_rfl : (proposition4_1 : Proposition4_1_LocalObstructionStmt) = proposition4_1 := rfl
theorem proposition4_2_rfl : (@proposition4_2.{u} : Proposition4_2_CollisionsStmt.{u}) = @proposition4_2.{u} := rfl
theorem proposition4_3_rfl : (@proposition4_3.{u} : Proposition4_3_BooleanStmt.{u}) = @proposition4_3.{u} := rfl
theorem proposition5_1_rfl : (proposition5_1 : Proposition5_1_FiveCycleStmt) = proposition5_1 := rfl

end HereditaryEKR.Audit

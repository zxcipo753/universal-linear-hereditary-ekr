module

public import HereditaryEKR.SpecGate
public import HereditaryEKR.WalshTrace
public import HereditaryEKR.AuxDownset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Section 4.2: Triple Collisions and Boolean Derivative / Cutoff Estimates (Propositions 4.2–4.3)

Formalizes:
- **Proposition 4.2** (`proposition4_2_collisions`): level star ratio `(1 - q)|K_i| ≤ |D_i^r|`,
  singleton collision count `N_K({i}) = 2|K_i|`, sharp triple-collision bound `N_K(T) ≤ 2 γ S`
  for `|T| ≥ 3`, and exact triple collision count on a `μ`-point simplex;
- **Proposition 4.3** (`proposition4_3_boolean`): centered Boolean derivative variance
  `τ ≥ b(1 - b)`, deletion bound Eq. (4.2), cosine-chord cutoff `τ < 1/4 → ∃ i, |ĥ({i})| > 1/2`,
  and exact sharpness via 3-variable majority `Maj_3`.
-/

namespace HereditaryEKR.BoolCollisions

open scoped BigOperators
open HereditaryEKR.SpecGate
open HereditaryEKR.WalshTrace
open HereditaryEKR.AuxDownset

universe u

/-! ## Proposition 4.2: Level ratio, singleton flips, and triple collisions -/

lemma star_level_ext_ineq {V : Type u} [DecidableEq V]
    {D : Finset (Finset V)} {μ : ℕ}
    (hD : IsHereditary D) (hμ : MinFacetGe D μ) (i : V) (k : ℕ) :
    (μ - k) * (starAt (level D k) i).card ≤ k * (starAt (level D (k + 1)) i).card := by
  refine double_count (starAt (level D k) i) (starAt (level D (k + 1)) i)
    (fun A A' => A ⊆ A') (μ - k) k ?_ ?_
  · intro A hA
    have hAlvl := (Finset.mem_filter.mp hA).1
    have hAD : A ∈ D := (Finset.mem_filter.mp hAlvl).1
    have hAc : A.card = k := (Finset.mem_filter.mp hAlvl).2
    have hiA : i ∈ A := (Finset.mem_filter.mp hA).2
    obtain ⟨F, hF, hAF⟩ := exists_facet_superset hAD
    have hFcard : μ ≤ F.card := hμ F hF
    let avail := F \ A
    have havail : μ - k ≤ avail.card := by
      dsimp only [avail]
      rw [Finset.card_sdiff_of_subset hAF, hAc]
      omega
    have hsub : avail.image (fun z => insert z A) ⊆
        (starAt (level D (k + 1)) i).filter (fun A' => A ⊆ A') := by
      intro A' hA'
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hA'
      have hzF : z ∈ F := (Finset.mem_sdiff.mp hz).1
      have hzA : z ∉ A := (Finset.mem_sdiff.mp hz).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩,
        Finset.mem_insert_of_mem hiA⟩, Finset.subset_insert z A⟩
      · exact hD hF.1 (Finset.insert_subset hzF hAF)
      · rw [Finset.card_insert_of_notMem hzA, hAc]
    have hinj : Set.InjOn (fun z => insert z A) (avail : Set V) := by
      intro z₁ hz₁ z₂ hz₂ heq
      dsimp only at heq
      have hz₁A : z₁ ∉ A := (Finset.mem_sdiff.mp hz₁).2
      have hmem : z₁ ∈ insert z₂ A := by rw [← heq]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hmem with rfl | h
      · rfl
      · exact False.elim (hz₁A h)
    calc
      μ - k ≤ avail.card := havail
      _ = (avail.image (fun z => insert z A)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((starAt (level D (k + 1)) i).filter (fun A' => A ⊆ A')).card := Finset.card_le_card hsub
  · intro A' hA'
    have hA'c : A'.card = k + 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hA').1).2
    have hiA' : i ∈ A' := (Finset.mem_filter.mp hA').2
    have hsub : (starAt (level D k) i).filter (fun A => A ⊆ A') ⊆
        (A'.erase i).image (fun z => A'.erase z) := by
      intro A hA
      have hA1 := (Finset.mem_filter.mp hA).1
      have hAA' := (Finset.mem_filter.mp hA).2
      have hAc : A.card = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hA1).1).2
      have hiA : i ∈ A := (Finset.mem_filter.mp hA1).2
      have hsdiff : (A' \ A).card = 1 := by
        rw [Finset.card_sdiff_of_subset hAA', hA'c, hAc]; omega
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hsdiff
      have hzmem : z ∈ A' \ A := hz ▸ Finset.mem_singleton_self z
      have hzA' : z ∈ A' := (Finset.mem_sdiff.mp hzmem).1
      have hzA : z ∉ A := (Finset.mem_sdiff.mp hzmem).2
      have hzi : z ≠ i := by rintro rfl; exact hzA hiA
      refine Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzi, hzA'⟩, ?_⟩
      ext y
      simp only [Finset.mem_erase]
      constructor
      · rintro ⟨hyz, hyA'⟩
        by_contra hyA
        have : y ∈ A' \ A := Finset.mem_sdiff.mpr ⟨hyA', hyA⟩
        rw [hz, Finset.mem_singleton] at this
        exact hyz this
      · intro hyA
        refine ⟨?_, hAA' hyA⟩
        intro hyz; subst hyz; exact hzA hyA
    calc
      ((starAt (level D k) i).filter (fun A => A ⊆ A')).card
        ≤ ((A'.erase i).image (fun z => A'.erase z)).card := Finset.card_le_card hsub
      _ ≤ (A'.erase i).card := Finset.card_image_le
      _ = k := by rw [Finset.card_erase_of_mem hiA', hA'c]; omega

lemma star_trunc_card_eq_sum {V : Type u} [DecidableEq V]
    (D : Finset (Finset V)) (r : ℕ) (i : V) :
    (starAt (truncation D r) i).card = ∑ k ∈ Finset.Icc 1 r, (starAt (level D k) i).card := by
  have heq : starAt (truncation D r) i = (Finset.Icc 1 r).biUnion (fun k => starAt (level D k) i) := by
    ext A
    simp only [starAt, truncation, level, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hAD, hAc⟩, hiA⟩
      exact ⟨A.card, ⟨Finset.card_pos.mpr ⟨i, hiA⟩, hAc⟩, ⟨hAD, rfl⟩, hiA⟩
    · rintro ⟨k, ⟨_, hkr⟩, ⟨hAD, rfl⟩, hiA⟩
      exact ⟨⟨hAD, hkr⟩, hiA⟩
  rw [heq]
  refine Finset.card_biUnion fun a _ b _ hab => ?_
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro A ha hb
  have h1 : A.card = a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have h2 : A.card = b := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
  exact hab (h1.symm.trans h2)

lemma star_level_ratio_bound {V : Type u} [DecidableEq V]
    {D : Finset (Finset V)} {μ r : ℕ}
    (hD : IsHereditary D) (hμ : MinFacetGe D μ) (hr : 2 ≤ r) (h2r : 2 * r ≤ μ) (i : V) :
    let K := truncation D r
    let q : ℝ := ((r : ℝ) - 1) / ((μ : ℝ) - (r : ℝ) + 1)
    (1 - q) * ((starAt K i).card : ℝ) ≤ ((starAt (level D r) i).card : ℝ) := by
  intro K q
  have hKsum : ((starAt K i).card : ℝ) = ∑ k ∈ Finset.Icc 1 r, ((starAt (level D k) i).card : ℝ) := by
    exact_mod_cast star_trunc_card_eq_sum D r i
  have hsplit : ∑ k ∈ Finset.Icc 1 r, ((starAt (level D k) i).card : ℝ) =
      (∑ k ∈ Finset.Icc 1 (r - 1), ((starAt (level D k) i).card : ℝ)) +
        ((starAt (level D r) i).card : ℝ) := by
    have hIcc : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : r ∉ Finset.Icc 1 (r - 1) := by simp; omega
    rw [hIcc, Finset.sum_insert hnot, add_comm]
  have hq_nn : 0 ≤ q := by
    dsimp [q]
    have h1 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have h2 : 2 * (r : ℝ) ≤ (μ : ℝ) := by exact_mod_cast h2r
    exact div_nonneg (by linarith) (by linarith)
  have hstep : ∀ k ∈ Finset.Icc 1 (r - 1),
      ((starAt (level D k) i).card : ℝ) ≤ q * ((starAt (level D (k + 1)) i).card : ℝ) := by
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkr := (Finset.mem_Icc.mp hk).2
    have hnat := star_level_ext_ineq hD hμ i k
    have hR : ((μ - k : ℕ) : ℝ) * ((starAt (level D k) i).card : ℝ) ≤
        (k : ℝ) * ((starAt (level D (k + 1)) i).card : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (show k ≤ μ by omega)] at hR
    have hden1 : 0 < (μ : ℝ) - (k : ℝ) := by
      have : (k : ℝ) < (μ : ℝ) := Nat.cast_lt.mpr (by omega)
      linarith
    have hden2 : 0 < (μ : ℝ) - (r : ℝ) + 1 := by
      have : (r : ℝ) ≤ (μ : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    have hratio : (k : ℝ) / ((μ : ℝ) - (k : ℝ)) ≤ q := by
      dsimp [q]
      rw [div_le_div_iff₀ hden1 hden2]
      have hkrR : (k : ℝ) ≤ (r : ℝ) - 1 := by
        have : (k : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (show k + 1 ≤ r by omega)
        linarith
      have hμ_nn : (0 : ℝ) ≤ (μ : ℝ) := Nat.cast_nonneg μ
      nlinarith
    have hdiv : ((starAt (level D k) i).card : ℝ) ≤
        (k : ℝ) / ((μ : ℝ) - (k : ℝ)) * ((starAt (level D (k + 1)) i).card : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hden1]; linarith
    exact le_trans hdiv (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _))
  have hshift_le : ∑ k ∈ Finset.Icc 1 (r - 1), ((starAt (level D (k + 1)) i).card : ℝ) ≤
      ((starAt K i).card : ℝ) := by
    rw [hKsum]
    have hrew : ∑ k ∈ Finset.Icc 1 (r - 1), ((starAt (level D (k + 1)) i).card : ℝ) =
        ∑ m ∈ Finset.Icc 2 r, ((starAt (level D m) i).card : ℝ) := by
      refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ h; dsimp only at h; omega
      · intro m hm
        have hm' := Finset.mem_Icc.mp (Finset.mem_coe.mp hm)
        exact ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro k _; rfl
    rw [hrew]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.cast_nonneg _
    intro m hm; have := Finset.mem_Icc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have hsum_le : ∑ k ∈ Finset.Icc 1 (r - 1), ((starAt (level D k) i).card : ℝ) ≤
      q * ((starAt K i).card : ℝ) := by
    calc
      ∑ k ∈ Finset.Icc 1 (r - 1), ((starAt (level D k) i).card : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 (r - 1), q * ((starAt (level D (k + 1)) i).card : ℝ) :=
            Finset.sum_le_sum hstep
      _ = q * ∑ k ∈ Finset.Icc 1 (r - 1), ((starAt (level D (k + 1)) i).card : ℝ) := by
            rw [← Finset.mul_sum]
      _ ≤ q * ((starAt K i).card : ℝ) := mul_le_mul_of_nonneg_left hshift_le hq_nn
  linarith

/-- Exact singleton collision count `N_L({i}) = 2 |L_i|` for any downset `L`. -/
theorem collisionCount_singleton {V : Type u} [DecidableEq V]
    {L : Finset (Finset V)} (hL : IsHereditary L) (i : V) :
    collisionCount L {i} = 2 * (starAt L i).card := by
  let C := L.filter (fun A => symmDiff A {i} ∈ L)
  let C1 := C.filter (fun A => i ∈ A)
  let C0 := C.filter (fun A => i ∉ A)
  have hpart : C.card = C1.card + C0.card := by
    have hu : C = C1 ∪ C0 := by ext A; simp only [C1, C0, Finset.mem_union, Finset.mem_filter]; tauto
    have hd : Disjoint C1 C0 := by
      rw [Finset.disjoint_left]; intro A h1 h0
      exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
    rw [hu, Finset.card_union_of_disjoint hd]
  have hC1_eq : C1 = starAt L i := by
    ext A
    simp only [C1, C, starAt, Finset.mem_filter]
    constructor
    · exact fun ⟨⟨hAL, _⟩, hiA⟩ => ⟨hAL, hiA⟩
    · rintro ⟨hAL, hiA⟩
      refine ⟨⟨hAL, ?_⟩, hiA⟩
      have hsd : symmDiff A {i} = A.erase i := by
        ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        by_cases hx : x = i
        · subst hx; simp [hiA]
        · simp [hx]
      rw [hsd]
      exact hL hAL (Finset.erase_subset i A)
  have hC0_card : C0.card = (starAt L i).card := by
    refine Finset.card_bij (fun A _ => insert i A) ?_ ?_ ?_
    · intro A hA
      have hAC := (Finset.mem_filter.mp hA).1
      have hiA : i ∉ A := (Finset.mem_filter.mp hA).2
      have hsd : symmDiff A {i} = insert i A := by
        ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        by_cases hx : x = i
        · subst hx; simp [hiA]
        · simp [hx]
      have hmem : insert i A ∈ L := hsd ▸ (Finset.mem_filter.mp hAC).2
      exact Finset.mem_filter.mpr ⟨hmem, Finset.mem_insert_self i A⟩
    · intro A₁ hA₁ A₂ hA₂ heq
      have h1 : i ∉ A₁ := (Finset.mem_filter.mp hA₁).2
      have h2 : i ∉ A₂ := (Finset.mem_filter.mp hA₂).2
      ext y
      by_cases hy : y = i
      · subst hy; exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
      · have := congrArg (fun s => y ∈ s) heq
        simpa [Finset.mem_insert, hy] using this
    · intro B hB
      have hBL : B ∈ L := (Finset.mem_filter.mp hB).1
      have hiB : i ∈ B := (Finset.mem_filter.mp hB).2
      refine ⟨B.erase i, ?_, Finset.insert_erase hiB⟩
      have hsd : symmDiff (B.erase i) {i} = B := by
        ext x; simp only [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_singleton]
        by_cases hx : x = i
        · subst hx; simp [hiB]
        · simp [hx]
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hL hBL (Finset.erase_subset i B),
        hsd.symm ▸ hBL⟩, Finset.notMem_erase i B⟩
  change C.card = 2 * (starAt L i).card
  rw [hpart, hC1_eq, hC0_card]; omega

/-! ### Triple replacement inequalities and exact polynomial identity -/

/-- Faces of `D^k` intersecting a triple `Q` in exactly `l` points. -/
def tripleSlice {V : Type u} [DecidableEq V]
    (D : Finset (Finset V)) (Q : Finset V) (k l : ℕ) : Finset (Finset V) :=
  (level D k).filter (fun A => (A ∩ Q).card = l)

lemma triple_sum_stars {V : Type u} [DecidableEq V]
    (D : Finset (Finset V)) (Q : Finset V) (hQ : Q.card = 3) (k : ℕ) :
    ∑ i ∈ Q, (starAt (level D k) i).card =
      (tripleSlice D Q k 1).card + 2 * (tripleSlice D Q k 2).card +
        3 * (tripleSlice D Q k 3).card := by
  have h1 : ∑ i ∈ Q, (starAt (level D k) i).card =
      ∑ A ∈ level D k, (A ∩ Q).card := by
    calc
      ∑ i ∈ Q, (starAt (level D k) i).card
        = ∑ i ∈ Q, ∑ A ∈ level D k, if i ∈ A then 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            unfold starAt; rw [Finset.card_filter]
      _ = ∑ A ∈ level D k, ∑ i ∈ Q, if i ∈ A then 1 else 0 := Finset.sum_comm
      _ = ∑ A ∈ level D k, (A ∩ Q).card := by
            refine Finset.sum_congr rfl fun A _ => ?_
            have : A ∩ Q = Q.filter (fun i => i ∈ A) := by
              ext i; simp [Finset.mem_inter, Finset.mem_filter, and_comm]
            rw [this, Finset.card_filter]
  rw [h1]
  have hpart : ∑ A ∈ level D k, (A ∩ Q).card =
      ∑ l ∈ Finset.range 4, ∑ A ∈ tripleSlice D Q k l, l := by
    have hcard_lt : ∀ A ∈ level D k, (A ∩ Q).card ∈ Finset.range 4 := by
      intro A _
      have : (A ∩ Q).card ≤ 3 := hQ ▸ Finset.card_le_card Finset.inter_subset_right
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to hcard_lt]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun A hA => ?_
    exact (Finset.mem_filter.mp hA).2
  rw [hpart]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_const, smul_eq_mul]
  ring

lemma triple_replace_2_1 {V : Type u} [DecidableEq V]
    {D : Finset (Finset V)} {Q : Finset V} {μ k : ℕ}
    (hD : IsHereditary D) (hμ : MinFacetGe D μ) (hQ : Q.card = 3) (hk : 2 ≤ k) :
    (μ - k - 1) * (tripleSlice D Q k 2).card ≤ (k - 1) * (tripleSlice D Q k 1).card := by
  have hdc : (2 * (μ - k - 1)) * (tripleSlice D Q k 2).card ≤
      (2 * (k - 1)) * (tripleSlice D Q k 1).card := by
    refine double_count (tripleSlice D Q k 2) (tripleSlice D Q k 1)
      (fun A A' => (A \ A').card = 1) (2 * (μ - k - 1)) (2 * (k - 1)) ?_ ?_
    · intro A hA
      have hAlvl := (Finset.mem_filter.mp hA).1
      have hAD : A ∈ D := (Finset.mem_filter.mp hAlvl).1
      have hAc : A.card = k := (Finset.mem_filter.mp hAlvl).2
      have hAQ : (A ∩ Q).card = 2 := (Finset.mem_filter.mp hA).2
      obtain ⟨F, hF, hAF⟩ := exists_facet_superset hAD
      have hFcard : μ ≤ F.card := hμ F hF
      let avail := F \ (A ∪ Q)
      have havail : μ - k - 1 ≤ avail.card := by
        dsimp only [avail]
        have h1 : F.card - (A ∪ Q).card ≤ (F \ (A ∪ Q)).card := Finset.le_card_sdiff _ _
        have h2 := Finset.card_union_add_card_inter A Q
        omega
      let pairs := (A ∩ Q) ×ˢ avail
      let f : V × V → Finset V := fun uv => insert uv.2 (A.erase uv.1)
      have hsub : pairs.image f ⊆ (tripleSlice D Q k 1).filter (fun A' => (A \ A').card = 1) := by
        intro A' hA'
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hA'
        have huAQ : u ∈ A ∩ Q := (Finset.mem_product.mp huv).1
        have huA : u ∈ A := (Finset.mem_inter.mp huAQ).1
        have huQ : u ∈ Q := (Finset.mem_inter.mp huAQ).2
        have hvF : v ∈ F := (Finset.mem_sdiff.mp (Finset.mem_product.mp huv).2).1
        have hvAUQ : v ∉ A ∪ Q := (Finset.mem_sdiff.mp (Finset.mem_product.mp huv).2).2
        have hvA : v ∉ A := fun h => hvAUQ (Finset.mem_union_left Q h)
        have hvQ : v ∉ Q := fun h => hvAUQ (Finset.mem_union_right A h)
        have hvAer : v ∉ A.erase u := fun h => hvA (Finset.mem_erase.mp h).2
        have hA'D : insert v (A.erase u) ∈ D :=
          hD hF.1 (Finset.insert_subset hvF (Finset.Subset.trans (Finset.erase_subset u A) hAF))
        have hA'c : (insert v (A.erase u)).card = k := by
          rw [Finset.card_insert_of_notMem hvAer, Finset.card_erase_of_mem huA, hAc]; omega
        have hA'Q : insert v (A.erase u) ∩ Q = (A ∩ Q).erase u := by
          ext w
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hwu, hwA⟩, hwQ⟩
            · exact False.elim (hvQ hwQ)
            · exact ⟨hwu, hwA, hwQ⟩
          · rintro ⟨hwu, hwA, hwQ⟩
            exact ⟨Or.inr ⟨hwu, hwA⟩, hwQ⟩
        have hA'Qc : (insert v (A.erase u) ∩ Q).card = 1 := by
          rw [hA'Q, Finset.card_erase_of_mem huAQ, hAQ]
        have hsdiff : A \ insert v (A.erase u) = {u} := by
          ext w
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨hwA, hwnot⟩
            by_contra hwu
            exact hwnot (Or.inr ⟨hwu, hwA⟩)
          · rintro rfl
            refine ⟨huA, ?_⟩
            rintro (rfl | ⟨hne, _⟩)
            · exact hvA huA
            · exact hne rfl
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hA'D, hA'c⟩,
          hA'Qc⟩, by rw [hsdiff, Finset.card_singleton]⟩
      have hinj : Set.InjOn f (pairs : Set (V × V)) := by
        intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
        dsimp only [f] at heq
        have hu₁A : u₁ ∈ A := (Finset.mem_inter.mp (Finset.mem_product.mp h1).1).1
        have hv₁A : v₁ ∉ A := fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_product.mp h1).2).2 (Finset.mem_union_left Q h)
        have hv₂A : v₂ ∉ A := fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_product.mp h2).2).2 (Finset.mem_union_left Q h)
        have hv_eq : v₁ = v₂ := by
          have hmem : v₁ ∈ insert v₂ (A.erase u₂) := heq ▸ Finset.mem_insert_self v₁ _
          rcases Finset.mem_insert.mp hmem with rfl | h
          · rfl
          · exact False.elim (hv₁A (Finset.mem_erase.mp h).2)
        have hu_eq : u₁ = u₂ := by
          by_contra hne
          have hmem : u₁ ∈ insert v₂ (A.erase u₂) :=
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hu₁A⟩)
          rw [← heq] at hmem
          rcases Finset.mem_insert.mp hmem with rfl | h
          · exact hv₁A hu₁A
          · exact (Finset.mem_erase.mp h).1 rfl
        exact Prod.ext hu_eq hv_eq
      calc
        2 * (μ - k - 1) ≤ (A ∩ Q).card * avail.card := by rw [hAQ]; exact Nat.mul_le_mul_left 2 havail
        _ = pairs.card := (Finset.card_product _ _).symm
        _ = (pairs.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((tripleSlice D Q k 1).filter (fun A' => (A \ A').card = 1)).card := Finset.card_le_card hsub
    · intro A' hA'
      have hA'c : A'.card = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hA').1).2
      have hA'Q : (A' ∩ Q).card = 1 := (Finset.mem_filter.mp hA').2
      let pairs := (A' \ Q) ×ˢ (Q \ A')
      let g : V × V → Finset V := fun vu => insert vu.2 (A'.erase vu.1)
      have hsub : (tripleSlice D Q k 2).filter (fun A => (A \ A').card = 1) ⊆ pairs.image g := by
        intro A hA
        have hA2 := (Finset.mem_filter.mp hA).1
        have hAA' : (A \ A').card = 1 := (Finset.mem_filter.mp hA).2
        have hAc : A.card = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hA2).1).2
        have hAQ : (A ∩ Q).card = 2 := (Finset.mem_filter.mp hA2).2
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hAA'
        have huAA' : u ∈ A \ A' := hu ▸ Finset.mem_singleton_self u
        have huA : u ∈ A := (Finset.mem_sdiff.mp huAA').1
        have huA' : u ∉ A' := (Finset.mem_sdiff.mp huAA').2
        have hA'A : (A' \ A).card = 1 := by
          have h1 := Finset.card_sdiff_add_card_inter A A'
          have h2 := Finset.card_sdiff_add_card_inter A' A
          rw [Finset.inter_comm] at h2
          omega
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hA'A
        have hvA'A : v ∈ A' \ A := hv ▸ Finset.mem_singleton_self v
        have hvA' : v ∈ A' := (Finset.mem_sdiff.mp hvA'A).1
        have hvA : v ∉ A := (Finset.mem_sdiff.mp hvA'A).2
        have hAeq : A = insert u (A'.erase v) := by
          ext w
          simp only [Finset.mem_insert, Finset.mem_erase]
          constructor
          · intro hwA
            by_cases hwu : w = u
            · exact Or.inl hwu
            · refine Or.inr ⟨by rintro rfl; exact hvA hwA, ?_⟩
              by_contra hwA'
              have : w ∈ A \ A' := Finset.mem_sdiff.mpr ⟨hwA, hwA'⟩
              rw [hu, Finset.mem_singleton] at this
              exact hwu this
          · rintro (rfl | ⟨hwv, hwA'⟩)
            · exact huA
            · by_contra hwA
              have : w ∈ A' \ A := Finset.mem_sdiff.mpr ⟨hwA', hwA⟩
              rw [hv, Finset.mem_singleton] at this
              exact hwv this
        -- Since `|A ∩ Q| = 2` and `|A' ∩ Q| = 1`, we MUST have `u ∈ Q` and `v ∉ Q`!
        have huQ : u ∈ Q := by
          by_contra huQ
          have hsubQ : A ∩ Q ⊆ A' ∩ Q := by
            intro w hw
            have hwA := (Finset.mem_inter.mp hw).1
            have hwQ := (Finset.mem_inter.mp hw).2
            rw [hAeq] at hwA
            rcases Finset.mem_insert.mp hwA with rfl | hmem
            · exact False.elim (huQ hwQ)
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hmem).2, hwQ⟩
          have := Finset.card_le_card hsubQ
          omega
        have hvQ : v ∉ Q := by
          intro hvQ
          have hAQ_eq : A ∩ Q ⊆ insert u ((A' ∩ Q).erase v) := by
            intro w hw
            have hwA := (Finset.mem_inter.mp hw).1
            have hwQ := (Finset.mem_inter.mp hw).2
            rw [hAeq] at hwA
            rcases Finset.mem_insert.mp hwA with rfl | hmem
            · exact Finset.mem_insert_self w _
            · have ⟨hwv, hwA'⟩ := Finset.mem_erase.mp hmem
              exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwv, Finset.mem_inter.mpr ⟨hwA', hwQ⟩⟩)
          have hle1 : (A ∩ Q).card ≤ (insert u ((A' ∩ Q).erase v)).card := Finset.card_le_card hAQ_eq
          have hle2 : (insert u ((A' ∩ Q).erase v)).card ≤ ((A' ∩ Q).erase v).card + 1 :=
            Finset.card_insert_le _ _
          have hvA'Q : v ∈ A' ∩ Q := Finset.mem_inter.mpr ⟨hvA', hvQ⟩
          have her : ((A' ∩ Q).erase v).card = 0 := by rw [Finset.card_erase_of_mem hvA'Q, hA'Q]
          omega
        refine Finset.mem_image.mpr ⟨(v, u), Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hvA', hvQ⟩,
          Finset.mem_sdiff.mpr ⟨huQ, huA'⟩⟩, hAeq.symm⟩
      have hcard_p1 : (A' \ Q).card = k - 1 := by
        have := Finset.card_sdiff_add_card_inter A' Q; omega
      have hcard_p2 : (Q \ A').card = 2 := by
        have := Finset.card_sdiff_add_card_inter Q A'
        rw [Finset.inter_comm] at this; omega
      calc
        ((tripleSlice D Q k 2).filter (fun A => (A \ A').card = 1)).card
          ≤ (pairs.image g).card := Finset.card_le_card hsub
        _ ≤ pairs.card := Finset.card_image_le
        _ = (A' \ Q).card * (Q \ A').card := Finset.card_product _ _
        _ = 2 * (k - 1) := by rw [hcard_p1, hcard_p2]; ring
  exact Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_assoc] using hdc) (by decide : 0 < 2)

lemma triple_replace_3_2 {V : Type u} [DecidableEq V]
    {D : Finset (Finset V)} {Q : Finset V} {μ k : ℕ}
    (hD : IsHereditary D) (hμ : MinFacetGe D μ) (hQ : Q.card = 3) (hk : 2 ≤ k) :
    3 * (μ - k) * (tripleSlice D Q k 3).card ≤ (k - 2) * (tripleSlice D Q k 2).card := by
  refine double_count (tripleSlice D Q k 3) (tripleSlice D Q k 2)
    (fun A A' => (A \ A').card = 1) (3 * (μ - k)) (k - 2) ?_ ?_
  · intro A hA
    have hAlvl := (Finset.mem_filter.mp hA).1
    have hAD : A ∈ D := (Finset.mem_filter.mp hAlvl).1
    have hAc : A.card = k := (Finset.mem_filter.mp hAlvl).2
    have hAQ : (A ∩ Q).card = 3 := (Finset.mem_filter.mp hA).2
    have hQsubA : Q ⊆ A := by
      have h1 : A ∩ Q = Q := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact h1 ▸ Finset.inter_subset_left
    obtain ⟨F, hF, hAF⟩ := exists_facet_superset hAD
    have hFcard : μ ≤ F.card := hμ F hF
    let avail := F \ A
    have havail : μ - k ≤ avail.card := by
      dsimp only [avail]; rw [Finset.card_sdiff_of_subset hAF, hAc]; omega
    let pairs := Q ×ˢ avail
    let f : V × V → Finset V := fun uv => insert uv.2 (A.erase uv.1)
    have hsub : pairs.image f ⊆ (tripleSlice D Q k 2).filter (fun A' => (A \ A').card = 1) := by
      intro A' hA'
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hA'
      have huQ : u ∈ Q := (Finset.mem_product.mp huv).1
      have huA : u ∈ A := hQsubA huQ
      have hvF : v ∈ F := (Finset.mem_sdiff.mp (Finset.mem_product.mp huv).2).1
      have hvA : v ∉ A := (Finset.mem_sdiff.mp (Finset.mem_product.mp huv).2).2
      have hvQ : v ∉ Q := fun h => hvA (hQsubA h)
      have hvAer : v ∉ A.erase u := fun h => hvA (Finset.mem_erase.mp h).2
      have hA'D : insert v (A.erase u) ∈ D :=
        hD hF.1 (Finset.insert_subset hvF (Finset.Subset.trans (Finset.erase_subset u A) hAF))
      have hA'c : (insert v (A.erase u)).card = k := by
        rw [Finset.card_insert_of_notMem hvAer, Finset.card_erase_of_mem huA, hAc]; omega
      have hA'Q : insert v (A.erase u) ∩ Q = Q.erase u := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hwu, _⟩, hwQ⟩
          · exact False.elim (hvQ hwQ)
          · exact ⟨hwu, hwQ⟩
        · rintro ⟨hwu, hwQ⟩
          exact ⟨Or.inr ⟨hwu, hQsubA hwQ⟩, hwQ⟩
      have hA'Qc : (insert v (A.erase u) ∩ Q).card = 2 := by
        rw [hA'Q, Finset.card_erase_of_mem huQ, hQ]
      have hsdiff : A \ insert v (A.erase u) = {u} := by
        ext w; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hwA, hwnot⟩
          by_contra hwu; exact hwnot (Or.inr ⟨hwu, hwA⟩)
        · rintro rfl
          refine ⟨huA, ?_⟩
          rintro (rfl | ⟨hne, _⟩)
          · exact hvA huA
          · exact hne rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hA'D, hA'c⟩,
        hA'Qc⟩, by rw [hsdiff, Finset.card_singleton]⟩
    have hinj : Set.InjOn f (pairs : Set (V × V)) := by
      intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
      dsimp only [f] at heq
      have hu₁A : u₁ ∈ A := hQsubA (Finset.mem_product.mp h1).1
      have hv₁A : v₁ ∉ A := (Finset.mem_sdiff.mp (Finset.mem_product.mp h1).2).2
      have hv_eq : v₁ = v₂ := by
        have hmem : v₁ ∈ insert v₂ (A.erase u₂) := heq ▸ Finset.mem_insert_self v₁ _
        rcases Finset.mem_insert.mp hmem with rfl | h
        · rfl
        · exact False.elim (hv₁A (Finset.mem_erase.mp h).2)
      have hu_eq : u₁ = u₂ := by
        by_contra hne
        have hmem : u₁ ∈ insert v₂ (A.erase u₂) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hu₁A⟩)
        rw [← heq] at hmem
        rcases Finset.mem_insert.mp hmem with rfl | h
        · exact hv₁A hu₁A
        · exact (Finset.mem_erase.mp h).1 rfl
      exact Prod.ext hu_eq hv_eq
    calc
      3 * (μ - k) ≤ Q.card * avail.card := by rw [hQ]; exact Nat.mul_le_mul_left 3 havail
      _ = pairs.card := (Finset.card_product _ _).symm
      _ = (pairs.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((tripleSlice D Q k 2).filter (fun A' => (A \ A').card = 1)).card := Finset.card_le_card hsub
  · intro A' hA'
    have hA'c : A'.card = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hA').1).2
    have hA'Q : (A' ∩ Q).card = 2 := (Finset.mem_filter.mp hA').2
    have hQA' : (Q \ A').card = 1 := by
      have := Finset.card_sdiff_add_card_inter Q A'
      rw [Finset.inter_comm] at this; omega
    obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hQA'
    have hsub : (tripleSlice D Q k 3).filter (fun A => (A \ A').card = 1) ⊆
        (A' \ Q).image (fun v => insert u₀ (A'.erase v)) := by
      intro A hA
      have hA3 := (Finset.mem_filter.mp hA).1
      have hAA' : (A \ A').card = 1 := (Finset.mem_filter.mp hA).2
      have hAc : A.card = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hA3).1).2
      have hAQ : (A ∩ Q).card = 3 := (Finset.mem_filter.mp hA3).2
      have hQsubA : Q ⊆ A := by
        have h1 : A ∩ Q = Q := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact h1 ▸ Finset.inter_subset_left
      have hu₀QA' : u₀ ∈ Q \ A' := hu₀ ▸ Finset.mem_singleton_self u₀
      have hu₀A : u₀ ∈ A := hQsubA (Finset.mem_sdiff.mp hu₀QA').1
      have hu₀A' : u₀ ∉ A' := (Finset.mem_sdiff.mp hu₀QA').2
      have hAA'_eq : A \ A' = {u₀} := by
        have h1 : {u₀} ⊆ A \ A' := Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hu₀A, hu₀A'⟩)
        exact (Finset.eq_of_subset_of_card_le h1 (by rw [Finset.card_singleton]; omega)).symm
      have hA'A : (A' \ A).card = 1 := by
        have h1 := Finset.card_sdiff_add_card_inter A A'
        have h2 := Finset.card_sdiff_add_card_inter A' A
        rw [Finset.inter_comm] at h2; omega
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hA'A
      have hvA'A : v ∈ A' \ A := hv ▸ Finset.mem_singleton_self v
      have hvA' : v ∈ A' := (Finset.mem_sdiff.mp hvA'A).1
      have hvA : v ∉ A := (Finset.mem_sdiff.mp hvA'A).2
      have hvQ : v ∉ Q := fun h => hvA (hQsubA h)
      refine Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hvA', hvQ⟩, ?_⟩
      ext w
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hwv, hwA'⟩)
        · exact hu₀A
        · by_contra hwA
          have : w ∈ A' \ A := Finset.mem_sdiff.mpr ⟨hwA', hwA⟩
          rw [hv, Finset.mem_singleton] at this; exact hwv this
      · intro hwA
        by_cases hwu : w = u₀
        · exact Or.inl hwu
        · refine Or.inr ⟨by rintro rfl; exact hvA hwA, ?_⟩
          by_contra hwA'
          have : w ∈ A \ A' := Finset.mem_sdiff.mpr ⟨hwA, hwA'⟩
          rw [hAA'_eq, Finset.mem_singleton] at this; exact hwu this
    have hcard_AQ : (A' \ Q).card = k - 2 := by
      have := Finset.card_sdiff_add_card_inter A' Q; omega
    calc
      ((tripleSlice D Q k 3).filter (fun A => (A \ A').card = 1)).card
        ≤ ((A' \ Q).image (fun v => insert u₀ (A'.erase v))).card := Finset.card_le_card hsub
      _ ≤ (A' \ Q).card := Finset.card_image_le
      _ = k - 2 := hcard_AQ

/-- Exact polynomial identity driving the triple-collision bound and simplex equality! -/
lemma triple_poly_identity (μ k Y₁ Y₂ Y₃ : ℝ) :
    ((μ - 1) * (μ - 2) - (μ - k) * (μ - 2 * k)) * (Y₁ + 2 * Y₂ + 3 * Y₃) -
      3 * (μ - 1) * (μ - 2) * (Y₂ + Y₃) =
    (3 * μ - 2 * k - 2) * ((k - 1) * Y₁ - (μ - k - 1) * Y₂) +
      (μ - 2 * k) * ((k - 2) * Y₂ - 3 * (μ - k) * Y₃) := by
  ring

lemma gammaParam_mono {μ k r : ℕ} (hk : k ≤ r) (h2r : 2 * r ≤ μ) (hr : 2 ≤ r) :
    gammaParam μ k ≤ gammaParam μ r := by
  unfold gammaParam
  have hden : 0 < ((μ : ℝ) - 1) * ((μ : ℝ) - 2) := by
    have : (4 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast (show 4 ≤ μ by omega)
    nlinarith
  have hnum : ((μ : ℝ) - (r : ℝ)) * ((μ : ℝ) - 2 * (r : ℝ)) ≤
      ((μ : ℝ) - (k : ℝ)) * ((μ : ℝ) - 2 * (k : ℝ)) := by
    have hkR : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hk
    have h2rR : 2 * (r : ℝ) ≤ (μ : ℝ) := by exact_mod_cast h2r
    nlinarith
  have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hden)
  linarith

lemma gammaParam_le_one {μ r : ℕ} (hr : 2 ≤ r) (h2r : 2 * r ≤ μ) :
    gammaParam μ r ≤ 1 := by
  unfold gammaParam
  have hden : 0 < ((μ : ℝ) - 1) * ((μ : ℝ) - 2) := by
    have : (4 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast (show 4 ≤ μ by omega)
    nlinarith
  have hnum : 0 ≤ ((μ : ℝ) - (r : ℝ)) * ((μ : ℝ) - 2 * (r : ℝ)) := by
    have h2rR : 2 * (r : ℝ) ≤ (μ : ℝ) := by exact_mod_cast h2r
    have hrR : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith
  have hdiv := div_nonneg hnum (le_of_lt hden)
  linarith

lemma triple_slice_le_gamma {V : Type u} [DecidableEq V]
    {D : Finset (Finset V)} {Q : Finset V} {μ k : ℕ}
    (hD : IsHereditary D) (hμ : MinFacetGe D μ) (hQ : Q.card = 3)
    (hk1 : 1 ≤ k) (h2k : 2 * k ≤ μ) (hμ4 : 4 ≤ μ) :
    ((tripleSlice D Q k 2).card : ℝ) + ((tripleSlice D Q k 3).card : ℝ) ≤
      gammaParam μ k / 3 * ∑ i ∈ Q, ((starAt (level D k) i).card : ℝ) := by
  by_cases hk2 : 2 ≤ k
  · have hsum_stars : ∑ i ∈ Q, ((starAt (level D k) i).card : ℝ) =
        ((tripleSlice D Q k 1).card : ℝ) + 2 * ((tripleSlice D Q k 2).card : ℝ) +
          3 * ((tripleSlice D Q k 3).card : ℝ) := by
      exact_mod_cast triple_sum_stars D Q hQ k
    rw [hsum_stars]
    have h21R : ((μ : ℝ) - (k : ℝ) - 1) * ((tripleSlice D Q k 2).card : ℝ) ≤
        ((k : ℝ) - 1) * ((tripleSlice D Q k 1).card : ℝ) := by
      have hnat := triple_replace_2_1 hD hμ hQ hk2
      have hR : ((μ - k - 1 : ℕ) : ℝ) * ((tripleSlice D Q k 2).card : ℝ) ≤
          ((k - 1 : ℕ) : ℝ) * ((tripleSlice D Q k 1).card : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (show 1 ≤ μ - k by omega), Nat.cast_sub (show k ≤ μ by omega),
        Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] at hR
      exact hR
    have h32R : 3 * ((μ : ℝ) - (k : ℝ)) * ((tripleSlice D Q k 3).card : ℝ) ≤
        ((k : ℝ) - 2) * ((tripleSlice D Q k 2).card : ℝ) := by
      have hnat := triple_replace_3_2 hD hμ hQ hk2
      have hR : (3 * (μ - k) : ℕ) * ((tripleSlice D Q k 3).card : ℝ) ≤
          ((k - 2 : ℕ) : ℝ) * ((tripleSlice D Q k 2).card : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (show k ≤ μ by omega),
        Nat.cast_sub (show 2 ≤ k by omega), Nat.cast_ofNat] at hR
      exact hR
    have hμR : (4 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ4
    have h2kR : 2 * (k : ℝ) ≤ (μ : ℝ) := by exact_mod_cast h2k
    have hden_pos : 0 < ((μ : ℝ) - 1) * ((μ : ℝ) - 2) := by nlinarith
    have hγ_rew : gammaParam μ k =
        (((μ : ℝ) - 1) * ((μ : ℝ) - 2) - ((μ : ℝ) - (k : ℝ)) * ((μ : ℝ) - 2 * (k : ℝ))) /
          (((μ : ℝ) - 1) * ((μ : ℝ) - 2)) := by
      unfold gammaParam
      rw [sub_div, div_self (ne_of_gt hden_pos)]
    rw [hγ_rew]
    have hpoly := triple_poly_identity (μ : ℝ) (k : ℝ) ((tripleSlice D Q k 1).card : ℝ)
      ((tripleSlice D Q k 2).card : ℝ) ((tripleSlice D Q k 3).card : ℝ)
    have hc1 : 0 ≤ 3 * (μ : ℝ) - 2 * (k : ℝ) - 2 := by nlinarith
    have hc2 : 0 ≤ (μ : ℝ) - 2 * (k : ℝ) := by linarith
    have hnn : 0 ≤ (3 * (μ : ℝ) - 2 * (k : ℝ) - 2) *
        (((k : ℝ) - 1) * ((tripleSlice D Q k 1).card : ℝ) -
          ((μ : ℝ) - (k : ℝ) - 1) * ((tripleSlice D Q k 2).card : ℝ)) +
        ((μ : ℝ) - 2 * (k : ℝ)) *
        (((k : ℝ) - 2) * ((tripleSlice D Q k 2).card : ℝ) -
          3 * ((μ : ℝ) - (k : ℝ)) * ((tripleSlice D Q k 3).card : ℝ)) := by
      exact add_nonneg (mul_nonneg hc1 (by linarith)) (mul_nonneg hc2 (by linarith))
    have hden3 : 0 < 3 * (((μ : ℝ) - 1) * ((μ : ℝ) - 2)) := by linarith
    have hrew_div :
        (((μ : ℝ) - 1) * ((μ : ℝ) - 2) - ((μ : ℝ) - (k : ℝ)) * ((μ : ℝ) - 2 * (k : ℝ))) /
          (((μ : ℝ) - 1) * ((μ : ℝ) - 2)) / 3 *
          (((tripleSlice D Q k 1).card : ℝ) + 2 * ((tripleSlice D Q k 2).card : ℝ) +
            3 * ((tripleSlice D Q k 3).card : ℝ)) =
        ((((μ : ℝ) - 1) * ((μ : ℝ) - 2) - ((μ : ℝ) - (k : ℝ)) * ((μ : ℝ) - 2 * (k : ℝ))) *
          (((tripleSlice D Q k 1).card : ℝ) + 2 * ((tripleSlice D Q k 2).card : ℝ) +
            3 * ((tripleSlice D Q k 3).card : ℝ))) / (3 * (((μ : ℝ) - 1) * ((μ : ℝ) - 2))) := by
      rw [div_div, div_mul_eq_mul_div, mul_comm (((μ : ℝ) - 1) * ((μ : ℝ) - 2)) 3]
    rw [hrew_div, le_div_iff₀ hden3]
    linarith
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    have h2e : tripleSlice D Q 1 2 = ∅ := by
      ext A; simp only [tripleSlice, level, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, hAc⟩, hAQ⟩
      have : (A ∩ Q).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
      omega
    have h3e : tripleSlice D Q 1 3 = ∅ := by
      ext A; simp only [tripleSlice, level, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, hAc⟩, hAQ⟩
      have : (A ∩ Q).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
      omega
    have hγ1 : gammaParam μ 1 = 0 := by
      unfold gammaParam
      have hden : ((μ : ℝ) - 1) * ((μ : ℝ) - 2) ≠ 0 := by
        have : (4 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ4
        nlinarith
      simp [div_self hden]
    simp [h2e, h3e, hγ1]

lemma triple_collision_pair {V : Type u} [DecidableEq V]
    (K : Finset (Finset V)) {T Q : Finset V} (hQT : Q ⊆ T) (hQ : Q.card = 3) :
    collisionCount K T =
      2 * (K.filter (fun A => symmDiff A T ∈ K ∧ 2 ≤ (A ∩ Q).card)).card := by
  let C := K.filter (fun A => symmDiff A T ∈ K)
  let Cge := C.filter (fun A => 2 ≤ (A ∩ Q).card)
  let Clt := C.filter (fun A => (A ∩ Q).card < 2)
  have hCge_eq : Cge = K.filter (fun A => symmDiff A T ∈ K ∧ 2 ≤ (A ∩ Q).card) := by
    ext A; simp [Cge, C, and_assoc]
  have hpart : C.card = Cge.card + Clt.card := by
    have hu : C = Cge ∪ Clt := by
      ext A; simp only [Cge, Clt, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h; by_cases h2 : 2 ≤ (A ∩ Q).card
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr ⟨h, by omega⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hd : Disjoint Cge Clt := by
      rw [Finset.disjoint_left]; intro A h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [hu, Finset.card_union_of_disjoint hd]
  have hsd_inter : ∀ A : Finset V, (symmDiff A T ∩ Q).card + (A ∩ Q).card = 3 := by
    intro A
    have h1 : symmDiff A T ∩ Q = Q \ (A ∩ Q) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hxA, hxT⟩ | ⟨_, hxA⟩, hxQ⟩
        · exact False.elim (hxT (hQT hxQ))
        · exact ⟨hxQ, fun h => hxA h.1⟩
      · rintro ⟨hxQ, hxAQ⟩
        exact ⟨Or.inr ⟨hQT hxQ, fun hxA => hxAQ ⟨hxA, hxQ⟩⟩, hxQ⟩
    rw [h1, Finset.card_sdiff_of_subset Finset.inter_subset_right, hQ]
    have : (A ∩ Q).card ≤ 3 := hQ ▸ Finset.card_le_card Finset.inter_subset_right
    omega
  have hcancel : ∀ X : Finset V, symmDiff (symmDiff X T) T = X := by
    intro X; rw [symmDiff_comm (symmDiff X T), symmDiff_comm X T, symmDiff_symmDiff_cancel_left]
  have hbij : Clt.card = Cge.card := by
    refine Finset.card_bij (fun A _ => symmDiff A T) ?_ ?_ ?_
    · intro A hA
      have hAC := (Finset.mem_filter.mp hA).1
      have hlt := (Finset.mem_filter.mp hA).2
      have hsum := hsd_inter A
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hAC).2, ?_⟩, by omega⟩
      rw [hcancel]; exact (Finset.mem_filter.mp hAC).1
    · intro A₁ _ A₂ _ heq
      have := congrArg (fun X => symmDiff X T) heq
      simpa [hcancel] using this
    · intro B hB
      have hBC := (Finset.mem_filter.mp hB).1
      have hge := (Finset.mem_filter.mp hB).2
      have hsum := hsd_inter B
      refine ⟨symmDiff B T, ?_, hcancel B⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hBC).2, ?_⟩, by omega⟩
      rw [hcancel]; exact (Finset.mem_filter.mp hBC).1
  change C.card = _
  rw [hpart, hbij, ← hCge_eq]
  omega

/-- Exact slice cardinality on the `μ`-point simplex: `|tripleSlice| = C(3, l) * C(μ - 3, k - l)`. -/
lemma simplex_tripleSlice_card {μ : ℕ} (Q : Finset (Fin μ)) (hQ : Q.card = 3) (k l : ℕ)
    (hlk : l ≤ k) :
    (tripleSlice (Finset.univ : Finset (Fin μ)).powerset Q k l).card =
      Nat.choose 3 l * Nat.choose (μ - 3) (k - l) := by
  let S := tripleSlice (Finset.univ : Finset (Fin μ)).powerset Q k l
  let pairs := Q.powersetCard l ×ˢ ((Finset.univ \ Q).powersetCard (k - l))
  have hbij : S.card = pairs.card := by
    refine Finset.card_bij (fun A _ => (A ∩ Q, A \ Q)) ?_ ?_ ?_
    · intro A hA
      have hAc : A.card = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
      have hAQ : (A ∩ Q).card = l := (Finset.mem_filter.mp hA).2
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hAQ⟩,
        Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
      · dsimp only
        have := Finset.card_sdiff_add_card_inter A Q; omega
    · intro A₁ _ A₂ _ heq
      have h1 : A₁ ∩ Q = A₂ ∩ Q := congrArg Prod.fst heq
      have h2 : A₁ \ Q = A₂ \ Q := congrArg Prod.snd heq
      have hu : ∀ A : Finset (Fin μ), (A ∩ Q) ∪ (A \ Q) = A := by
        intro A; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← hu A₁, ← hu A₂, h1, h2]
    · rintro ⟨X, Y⟩ hXY
      have hXQ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hXY).1).1
      have hXc := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hXY).1).2
      have hYc_sub := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hXY).2).1
      have hYc := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hXY).2).2
      have hdisj : Disjoint X Y := by
        rw [Finset.disjoint_left]; intro x hxX hxY
        exact (Finset.mem_sdiff.mp (hYc_sub hxY)).2 (hXQ hxX)
      have hYQ : Disjoint Y Q := by
        rw [Finset.disjoint_left]; intro x hxY hxQ
        exact (Finset.mem_sdiff.mp (hYc_sub hxY)).2 hxQ
      have hinter : (X ∪ Y) ∩ Q = X := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxX | hxY, hxQ⟩
          · exact hxX
          · exact False.elim (Finset.disjoint_left.mp hYQ hxY hxQ)
        · intro hxX; exact ⟨Or.inl hxX, hXQ hxX⟩
      have hsdiff : (X ∪ Y) \ Q = Y := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxX | hxY, hxQ⟩
          · exact False.elim (hxQ (hXQ hxX))
          · exact hxY
        · intro hxY; exact ⟨Or.inr hxY, fun hxQ => Finset.disjoint_left.mp hYQ hxY hxQ⟩
      refine ⟨X ∪ Y, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.subset_univ _), ?_⟩, by rw [hinter, hXc]⟩, Prod.ext hinter hsdiff⟩
      rw [Finset.card_union_of_disjoint hdisj, hXc, hYc]; omega
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hQ,
    Finset.card_sdiff_of_subset (Finset.subset_univ Q), Finset.card_univ, Fintype.card_fin, hQ]

/-- **Proposition 4.2**: Star level ratio, singleton collisions, triple collision bound, and
exact simplex triple count. -/
theorem proposition4_2_collisions : Proposition4_2_CollisionsStmt.{u} := by
  refine ⟨?_, ?_⟩
  · intro V _ D μ r hD hμ hr h2r K S q
    refine ⟨fun i => star_level_ratio_bound hD hμ hr h2r i, ?_, ?_⟩
    · intro i
      have hKher : IsHereditary K := fun A B hB hAB =>
        Finset.mem_filter.mpr ⟨hD (Finset.mem_filter.mp hB).1 hAB,
          le_trans (Finset.card_le_card hAB) (Finset.mem_filter.mp hB).2⟩
      exact collisionCount_singleton hKher i
    · intro T hT3
      obtain ⟨Q, hQT, hQ⟩ := Finset.exists_subset_card_eq hT3
      rw [triple_collision_pair K hQT hQ]
      have hsub_union :
          K.filter (fun A => symmDiff A T ∈ K ∧ 2 ≤ (A ∩ Q).card) ⊆
            (Finset.Icc 1 r).biUnion (fun k => tripleSlice D Q k 2 ∪ tripleSlice D Q k 3) := by
        intro A hA
        have hAK := (Finset.mem_filter.mp hA).1
        have hAD : A ∈ D := (Finset.mem_filter.mp hAK).1
        have hAle : A.card ≤ r := (Finset.mem_filter.mp hAK).2
        have hAQ2 : 2 ≤ (A ∩ Q).card := (Finset.mem_filter.mp hA).2.2
        have hAQ3 : (A ∩ Q).card ≤ 3 := hQ ▸ Finset.card_le_card Finset.inter_subset_right
        have hApos : 1 ≤ A.card := by
          have : (A ∩ Q).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left; omega
        refine Finset.mem_biUnion.mpr ⟨A.card, Finset.mem_Icc.mpr ⟨hApos, hAle⟩, ?_⟩
        by_cases h2 : (A ∩ Q).card = 2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hAD, rfl⟩, h2⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hAD, rfl⟩, by omega⟩)
      have hcard_ub :
          (K.filter (fun A => symmDiff A T ∈ K ∧ 2 ≤ (A ∩ Q).card)).card ≤
            ∑ k ∈ Finset.Icc 1 r, ((tripleSlice D Q k 2).card + (tripleSlice D Q k 3).card) := by
        calc
          (K.filter (fun A => symmDiff A T ∈ K ∧ 2 ≤ (A ∩ Q).card)).card
            ≤ ((Finset.Icc 1 r).biUnion (fun k => tripleSlice D Q k 2 ∪ tripleSlice D Q k 3)).card :=
                Finset.card_le_card hsub_union
          _ ≤ ∑ k ∈ Finset.Icc 1 r, (tripleSlice D Q k 2 ∪ tripleSlice D Q k 3).card :=
                Finset.card_biUnion_le
          _ ≤ ∑ k ∈ Finset.Icc 1 r, ((tripleSlice D Q k 2).card + (tripleSlice D Q k 3).card) :=
                Finset.sum_le_sum fun k _ => Finset.card_union_le _ _
      have hcard_ubR :
          ((K.filter (fun A => symmDiff A T ∈ K ∧ 2 ≤ (A ∩ Q).card)).card : ℝ) ≤
            ∑ k ∈ Finset.Icc 1 r, (((tripleSlice D Q k 2).card : ℝ) + ((tripleSlice D Q k 3).card : ℝ)) := by
        exact_mod_cast hcard_ub
      have hsum_le :
          ∑ k ∈ Finset.Icc 1 r, (((tripleSlice D Q k 2).card : ℝ) + ((tripleSlice D Q k 3).card : ℝ)) ≤
            gammaParam μ r * (S : ℝ) := by
        have h1 :
            ∑ k ∈ Finset.Icc 1 r, (((tripleSlice D Q k 2).card : ℝ) + ((tripleSlice D Q k 3).card : ℝ)) ≤
              ∑ k ∈ Finset.Icc 1 r,
                (gammaParam μ r / 3 * ∑ i ∈ Q, ((starAt (level D k) i).card : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hkr := (Finset.mem_Icc.mp hk).2
          have hslice := triple_slice_le_gamma hD hμ hQ hk1 (by omega) (by omega)
          have hmono := gammaParam_mono hkr h2r hr
          have hsum_nn : 0 ≤ ∑ i ∈ Q, ((starAt (level D k) i).card : ℝ) :=
            Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          exact le_trans hslice (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmono (by norm_num)) hsum_nn)
        have h2 :
            ∑ k ∈ Finset.Icc 1 r, (gammaParam μ r / 3 * ∑ i ∈ Q, ((starAt (level D k) i).card : ℝ)) =
              gammaParam μ r / 3 * ∑ i ∈ Q, ((starAt K i).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          exact_mod_cast (star_trunc_card_eq_sum D r i).symm
        have hstar_le_S : ∀ i : V, (starAt K i).card ≤ S := by
          intro i
          by_cases hi : i ∈ support D
          · exact Finset.le_sup (f := fun v => (starAt K v).card) hi
          · have hempty : starAt K i = ∅ := by
              ext A; simp only [starAt, K, truncation, Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨⟨hAD, _⟩, hiA⟩
              exact hi (Finset.mem_biUnion.mpr ⟨A, hAD, hiA⟩)
            rw [hempty, Finset.card_empty]; exact Nat.zero_le _
        have h3 : ∑ i ∈ Q, ((starAt K i).card : ℝ) ≤ 3 * (S : ℝ) := by
          calc
            ∑ i ∈ Q, ((starAt K i).card : ℝ) ≤ ∑ _i ∈ Q, (S : ℝ) :=
                Finset.sum_le_sum fun i _ => Nat.cast_le.mpr (hstar_le_S i)
            _ = (Q.card : ℝ) * (S : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = 3 * (S : ℝ) := by rw [hQ]; norm_num
        have hγ_nn : 0 ≤ gammaParam μ r := by
          have := gammaParam_mono (k := 1) (by omega) h2r hr
          have hγ1 : gammaParam μ 1 = 0 := by
            unfold gammaParam
            have hden : ((μ : ℝ) - 1) * ((μ : ℝ) - 2) ≠ 0 := by
              have : (4 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast (show 4 ≤ μ by omega)
              nlinarith
            simp [div_self hden]
          linarith
        calc
          ∑ k ∈ Finset.Icc 1 r, (((tripleSlice D Q k 2).card : ℝ) + ((tripleSlice D Q k 3).card : ℝ))
            ≤ gammaParam μ r / 3 * ∑ i ∈ Q, ((starAt K i).card : ℝ) := by linarith
          _ ≤ gammaParam μ r / 3 * (3 * (S : ℝ)) :=
              mul_le_mul_of_nonneg_left h3 (div_nonneg hγ_nn (by norm_num))
          _ = gammaParam μ r * (S : ℝ) := by ring
      push_cast
      linarith
  · -- Part 2: Exact triple collision count on a `μ`-point simplex
    intro μ r Q hr h2r hQ K
    let D := (Finset.univ : Finset (Fin μ)).powerset
    rw [triple_collision_pair K (Finset.Subset.refl Q) hQ]
    -- Every `A ∈ K` with `2 ≤ |A ∩ Q|` automatically satisfies `A Δ Q ∈ K`
    have hfilt_eq :
        K.filter (fun A => symmDiff A Q ∈ K ∧ 2 ≤ (A ∩ Q).card) =
          (Finset.Icc 1 r).biUnion (fun k => tripleSlice D Q k 2 ∪ tripleSlice D Q k 3) := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_union,
        tripleSlice, level, K, truncation, D, Finset.mem_powerset, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hAle, _, hAQ2⟩
        have hAQ3 : (A ∩ Q).card ≤ 3 := hQ ▸ Finset.card_le_card Finset.inter_subset_right
        have hApos : 1 ≤ A.card := by
          have : (A ∩ Q).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left; omega
        refine ⟨A.card, ⟨hApos, hAle⟩, ?_⟩
        by_cases h2 : (A ∩ Q).card = 2
        · exact Or.inl ⟨rfl, h2⟩
        · exact Or.inr ⟨rfl, by omega⟩
      · rintro ⟨k, ⟨_, hkr⟩, ⟨rfl, h2⟩ | ⟨rfl, h3⟩⟩
        · have hsd := card_symmDiff_add_two_inter A Q
          exact ⟨hkr, by omega, by omega⟩
        · have hsd := card_symmDiff_add_two_inter A Q
          exact ⟨hkr, by omega, by omega⟩
    have hcard_eq :
        (K.filter (fun A => symmDiff A Q ∈ K ∧ 2 ≤ (A ∩ Q).card)).card =
          ∑ k ∈ Finset.Icc 1 r, ((tripleSlice D Q k 2).card + (tripleSlice D Q k 3).card) := by
      rw [hfilt_eq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun k _ => Finset.card_union_of_disjoint ?_
        rw [Finset.disjoint_left]; intro A h2 h3
        have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h3).2; omega
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro A ha hb
        have h1 : A.card = a := by
          rcases Finset.mem_union.mp ha with h | h <;>
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
        have h2 : A.card = b := by
          rcases Finset.mem_union.mp hb with h | h <;>
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
        exact hab (h1.symm.trans h2)
    rw [hcard_eq]
    push_cast
    have hdiv2 : (2 : ℝ) * (∑ k ∈ Finset.Icc 1 r,
        (((tripleSlice D Q k 2).card : ℝ) + ((tripleSlice D Q k 3).card : ℝ))) / 2 =
        ∑ k ∈ Finset.Icc 1 r, (((tripleSlice D Q k 2).card : ℝ) + ((tripleSlice D Q k 3).card : ℝ)) := by
      ring
    rw [hdiv2]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkr := (Finset.mem_Icc.mp hk).2
    by_cases hk2 : 2 ≤ k
    · -- Verify exact equalities `(μ - k - 1) * Y_2 = (k - 1) * Y_1` and `3 * (μ - k) * Y_3 = (k - 2) * Y_2`
      have hY1 := simplex_tripleSlice_card Q hQ k 1 (by omega)
      have hY2 := simplex_tripleSlice_card Q hQ k 2 (by omega)
      have h21_eq : ((μ : ℝ) - (k : ℝ) - 1) * ((tripleSlice D Q k 2).card : ℝ) =
          ((k : ℝ) - 1) * ((tripleSlice D Q k 1).card : ℝ) := by
        have hnat : (μ - k - 1) * (Nat.choose 3 2 * Nat.choose (μ - 3) (k - 2)) =
            (k - 1) * (Nat.choose 3 1 * Nat.choose (μ - 3) (k - 1)) := by
          have habs := Nat.choose_succ_right_eq (μ - 3) (k - 2)
          have h1 : k - 2 + 1 = k - 1 := by omega
          have h2 : μ - 3 - (k - 2) = μ - k - 1 := by omega
          rw [h1, h2] at habs
          have hc32 : Nat.choose 3 2 = 3 := by decide
          have hc31 : Nat.choose 3 1 = 3 := by decide
          rw [hc32, hc31]
          linarith
        have hR : ((μ - k - 1 : ℕ) : ℝ) * ((tripleSlice D Q k 2).card : ℝ) =
            ((k - 1 : ℕ) : ℝ) * ((tripleSlice D Q k 1).card : ℝ) := by
          rw [hY2, hY1]; exact_mod_cast hnat
        rw [Nat.cast_sub (show 1 ≤ μ - k by omega), Nat.cast_sub (show k ≤ μ by omega),
          Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] at hR
        exact hR
      have h32_eq : 3 * ((μ : ℝ) - (k : ℝ)) * ((tripleSlice D Q k 3).card : ℝ) =
          ((k : ℝ) - 2) * ((tripleSlice D Q k 2).card : ℝ) := by
        by_cases hk3 : 3 ≤ k
        · have hY3 := simplex_tripleSlice_card Q hQ k 3 hk3
          have hnat : 3 * (μ - k) * (Nat.choose 3 3 * Nat.choose (μ - 3) (k - 3)) =
              (k - 2) * (Nat.choose 3 2 * Nat.choose (μ - 3) (k - 2)) := by
            have habs := Nat.choose_succ_right_eq (μ - 3) (k - 3)
            have h1 : k - 3 + 1 = k - 2 := by omega
            have h2 : μ - 3 - (k - 3) = μ - k := by omega
            rw [h1, h2] at habs
            have hc33 : Nat.choose 3 3 = 1 := by decide
            have hc32 : Nat.choose 3 2 = 3 := by decide
            rw [hc33, hc32]
            linarith
          have hR : (3 * (μ - k) : ℕ) * ((tripleSlice D Q k 3).card : ℝ) =
              ((k - 2 : ℕ) : ℝ) * ((tripleSlice D Q k 2).card : ℝ) := by
            rw [hY3, hY2]; exact_mod_cast hnat
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (show k ≤ μ by omega),
            Nat.cast_sub (show 2 ≤ k by omega), Nat.cast_ofNat] at hR
          exact hR
        · have hk_eq2 : k = 2 := by omega
          subst hk_eq2
          have h3e : tripleSlice D Q 2 3 = ∅ := by
            ext A; simp only [tripleSlice, level, Finset.mem_filter, Finset.notMem_empty, iff_false]
            rintro ⟨⟨_, hAc⟩, hAQ⟩
            have : (A ∩ Q).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
            omega
          simp [h3e]
      have hstar_card : ∀ i : Fin μ, (starAt (level D k) i).card = Nat.choose (μ - 1) (k - 1) := by
        intro i
        have hbij : starAt (level D k) i =
            (((Finset.univ : Finset (Fin μ)).erase i).powersetCard (k - 1)).image (insert i) := by
          ext A
          simp only [starAt, level, D, Finset.mem_filter, Finset.mem_powerset,
            Finset.subset_univ, true_and, Finset.mem_image, Finset.mem_powersetCard]
          constructor
          · rintro ⟨hAc, hiA⟩
            refine ⟨A.erase i, ⟨?_, ?_⟩, Finset.insert_erase hiA⟩
            · intro y hy; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ y⟩
            · rw [Finset.card_erase_of_mem hiA, hAc]
          · rintro ⟨S, ⟨hsub, hSc⟩, rfl⟩
            have hiS : i ∉ S := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
            exact ⟨by rw [Finset.card_insert_of_notMem hiS, hSc]; omega, Finset.mem_insert_self i S⟩
        have hinj : Set.InjOn (insert i)
            ((((Finset.univ : Finset (Fin μ)).erase i).powersetCard (k - 1)) : Set (Finset (Fin μ))) := by
          intro S₁ hS₁ S₂ hS₂ heq
          have h1 : i ∉ S₁ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS₁).1 h)).1 rfl
          have h2 : i ∉ S₂ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS₂).1 h)).1 rfl
          ext y
          by_cases hy : y = i
          · subst hy; exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
          · have := congrArg (fun s => y ∈ s) heq
            simpa [Finset.mem_insert, hy] using this
        rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_powersetCard,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hsum_stars : ((tripleSlice D Q k 1).card : ℝ) + 2 * ((tripleSlice D Q k 2).card : ℝ) +
          3 * ((tripleSlice D Q k 3).card : ℝ) = 3 * (Nat.choose (μ - 1) (k - 1) : ℝ) := by
        have hnat := triple_sum_stars D Q hQ k
        have hstars : ∑ i ∈ Q, (starAt (level D k) i).card = 3 * Nat.choose (μ - 1) (k - 1) := by
          calc
            ∑ i ∈ Q, (starAt (level D k) i).card = ∑ _i ∈ Q, Nat.choose (μ - 1) (k - 1) :=
                Finset.sum_congr rfl fun i _ => hstar_card i
            _ = Q.card * Nat.choose (μ - 1) (k - 1) := by rw [Finset.sum_const, smul_eq_mul]
            _ = 3 * Nat.choose (μ - 1) (k - 1) := by rw [hQ]
        have hR : ((tripleSlice D Q k 1).card : ℝ) + 2 * ((tripleSlice D Q k 2).card : ℝ) +
            3 * ((tripleSlice D Q k 3).card : ℝ) = ((3 * Nat.choose (μ - 1) (k - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat.symm.trans hstars
        simpa using hR
      have hpoly := triple_poly_identity (μ : ℝ) (k : ℝ) ((tripleSlice D Q k 1).card : ℝ)
        ((tripleSlice D Q k 2).card : ℝ) ((tripleSlice D Q k 3).card : ℝ)
      rw [hsum_stars, show ((k : ℝ) - 1) * ((tripleSlice D Q k 1).card : ℝ) -
          ((μ : ℝ) - (k : ℝ) - 1) * ((tripleSlice D Q k 2).card : ℝ) = 0 by linarith,
        show ((k : ℝ) - 2) * ((tripleSlice D Q k 2).card : ℝ) -
          3 * ((μ : ℝ) - (k : ℝ)) * ((tripleSlice D Q k 3).card : ℝ) = 0 by linarith] at hpoly
      have hden_pos : 0 < ((μ : ℝ) - 1) * ((μ : ℝ) - 2) := by
        have : (4 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast (show 4 ≤ μ by omega)
        nlinarith
      have hγ_rew : gammaParam μ k =
          (((μ : ℝ) - 1) * ((μ : ℝ) - 2) - ((μ : ℝ) - (k : ℝ)) * ((μ : ℝ) - 2 * (k : ℝ))) /
            (((μ : ℝ) - 1) * ((μ : ℝ) - 2)) := by
        unfold gammaParam
        rw [sub_div, div_self (ne_of_gt hden_pos)]
      rw [hγ_rew, div_mul_eq_mul_div, eq_div_iff (ne_of_gt hden_pos)]
      linarith
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      have h2e : tripleSlice D Q 1 2 = ∅ := by
        ext A; simp only [tripleSlice, level, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hAc⟩, hAQ⟩
        have : (A ∩ Q).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left; omega
      have h3e : tripleSlice D Q 1 3 = ∅ := by
        ext A; simp only [tripleSlice, level, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hAc⟩, hAQ⟩
        have : (A ∩ Q).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left; omega
      have hγ1 : gammaParam μ 1 = 0 := by
        unfold gammaParam
        have hden : ((μ : ℝ) - 1) * ((μ : ℝ) - 2) ≠ 0 := by
          have : (4 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast (show 4 ≤ μ by omega)
          nlinarith
        simp [div_self hden]
      simp [h2e, h3e, hγ1]

/-! ## Proposition 4.3 Part 1: Boolean derivative variance and deletion bound -/

/-- Boolean derivative variance identity for any monotone odd sign function `h = signOf U`:
`0 ≤ b ≤ 1` and `∑_{x ∈ S, |S| ≥ 3} ĥ(S)^2 = b(1 - b)` where `b = -ĥ({x})`. -/
lemma centered_derivative_variance {V : Type u} [Fintype V] [DecidableEq V]
    (U : Finset (Finset V)) (hU : IsUpset U) (hSD : IsSelfDual U) (x : V) :
    let h := signOf U
    let b := -walshCoeff h {x}
    0 ≤ b ∧ b ≤ 1 ∧
    ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => x ∈ S ∧ 3 ≤ S.card),
      (walshCoeff h S) ^ 2 = b * (1 - b) := by
  intro h b
  let Vx : Finset V := Finset.univ.erase x
  have hVx_card : Vx.card + 1 = Fintype.card V := by
    dsimp [Vx]
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
    omega
  have hpow_split : (2 : ℝ) ^ Fintype.card V = 2 * (2 : ℝ) ^ Vx.card := by
    rw [← hVx_card, pow_succ']
  let Dx : Finset V → ℝ := fun A => (h (insert x A) - h A) / 2
  have hDx_01 : ∀ A ∈ Vx.powerset, Dx A = 0 ∨ Dx A = 1 := by
    intro A _
    dsimp only [Dx, h, signOf]
    by_cases hA : A ∈ U
    · have hAx : insert x A ∈ U := hU hA (Finset.subset_insert x A)
      simp [hA, hAx]
    · by_cases hAx : insert x A ∈ U <;> simp [hA, hAx]
  -- Partition `Finset.univ : Finset (Finset V)` into `Vx.powerset` and `Vx.powerset.image (insert x)`
  have huniv_split : ∀ f : Finset V → ℝ,
      ∑ A : Finset V, f A = ∑ A ∈ Vx.powerset, (f A + f (insert x A)) := by
    intro f
    have hu : (Finset.univ : Finset (Finset V)) = Vx.powerset ∪ Vx.powerset.image (insert x) := by
      ext A
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_powerset, Finset.mem_image, true_iff,
        Vx]
      by_cases hxA : x ∈ A
      · refine Or.inr ⟨A.erase x, ?_, Finset.insert_erase hxA⟩
        intro y hy; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ y⟩
      · refine Or.inl fun y hy => Finset.mem_erase.mpr ⟨by rintro rfl; exact hxA hy, Finset.mem_univ y⟩
    have hd : Disjoint Vx.powerset (Vx.powerset.image (insert x)) := by
      rw [Finset.disjoint_left]; intro A h1 h2
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp h2
      exact (Finset.mem_erase.mp (Finset.mem_powerset.mp h1 (Finset.mem_insert_self x T))).1 rfl
    have hinj : Set.InjOn (insert x) (Vx.powerset : Set (Finset V)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      have h1 : x ∉ T₁ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₁ h)).1 rfl
      have h2 : x ∉ T₂ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₂ h)).1 rfl
      ext y
      by_cases hy : y = x
      · subst hy; exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
      · have := congrArg (fun s => y ∈ s) heq
        simpa [Finset.mem_insert, hy] using this
    rw [hu, Finset.sum_union hd, Finset.sum_image hinj, ← Finset.sum_add_distrib]
  -- Mean of `Dx` on `Vx.powerset` equals `b = -walshCoeff h {x}`
  have hb_eq : b = ((1 : ℝ) / (2 : ℝ) ^ Vx.card) * ∑ A ∈ Vx.powerset, Dx A := by
    dsimp only [b, walshCoeff]
    rw [hpow_split, huniv_split]
    have hterm : ∀ A ∈ Vx.powerset,
        h A * walshChar {x} A + h (insert x A) * walshChar {x} (insert x A) = -2 * Dx A := by
      intro A hA
      have hxA : x ∉ A := fun h' => (Finset.mem_erase.mp (Finset.mem_powerset.mp hA h')).1 rfl
      have h1 : walshChar {x} A = 1 := by
        have : ({x} : Finset V) ∩ A = ∅ := by ext y; simp; rintro rfl; exact hxA
        simp [walshChar, this]
      have h2 : walshChar {x} (insert x A) = -1 := by
        have : ({x} : Finset V) ∩ insert x A = {x} := by
          ext y; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert]
          constructor
          · exact fun h => h.1
          · rintro rfl; exact ⟨rfl, Or.inl rfl⟩
        simp [walshChar, this]
      rw [h1, h2]; dsimp [Dx]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hpow_ne : (2 : ℝ) ^ Vx.card ≠ 0 := by positivity
    field_simp [hpow_ne]
  have hb_bounds : 0 ≤ b ∧ b ≤ 1 := by
    rw [hb_eq]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Vx.card := by positivity
    constructor
    · refine mul_nonneg (div_nonneg zero_le_one (le_of_lt hpow_pos)) (Finset.sum_nonneg fun A hA => ?_)
      rcases hDx_01 A hA with h0 | h1 <;> linarith
    · have hsum_le : ∑ A ∈ Vx.powerset, Dx A ≤ (2 : ℝ) ^ Vx.card := by
        calc
          ∑ A ∈ Vx.powerset, Dx A ≤ ∑ _A ∈ Vx.powerset, (1 : ℝ) := by
              refine Finset.sum_le_sum fun A hA => ?_
              rcases hDx_01 A hA with h0 | h1 <;> linarith
          _ = (Vx.powerset.card : ℝ) := by simp
          _ = (2 : ℝ) ^ Vx.card := by rw [Finset.card_powerset]; norm_cast
      rw [one_div_mul_eq_div, div_le_one hpow_pos]
      exact hsum_le
  -- Walsh expansion of `Dx` on `Vx.powerset`: `Dx A = - ∑_{T ⊆ Vx} ĥ(insert x T) χ_T(A)`
  have hDx_walsh : ∀ A ∈ Vx.powerset,
      Dx A = -∑ T ∈ Vx.powerset, walshCoeff h (insert x T) * walshChar T A := by
    intro A hA
    have hxA : x ∉ A := fun h' => (Finset.mem_erase.mp (Finset.mem_powerset.mp hA h')).1 rfl
    have hinv1 := walsh_inversion h (insert x A)
    have hinv0 := walsh_inversion h A
    rw [huniv_split] at hinv1 hinv0
    dsimp only [Dx]
    rw [← hinv1, ← hinv0, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    have hdiv : (∑ T ∈ Vx.powerset,
        ((walshCoeff h T * walshChar T (insert x A) +
          walshCoeff h (insert x T) * walshChar (insert x T) (insert x A)) -
        (walshCoeff h T * walshChar T A +
          walshCoeff h (insert x T) * walshChar (insert x T) A))) / 2 =
        ∑ T ∈ Vx.powerset, -(walshCoeff h (insert x T) * walshChar T A) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hxT : x ∉ T := fun h' => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h')).1 rfl
      have hc1 : walshChar T (insert x A) = walshChar T A := by
        rw [walshChar_comm, walshChar_insert_left hxA T, walshChar_comm]
        simp [hxT]
      have hc2 : walshChar (insert x T) A = walshChar T A := by
        rw [walshChar_insert_left hxT A]
        simp [hxA]
      have hc3 : walshChar (insert x T) (insert x A) = -walshChar T A := by
        rw [walshChar_insert_left hxT (insert x A), hc1]
        simp
      rw [hc1, hc2, hc3]; ring
    exact hdiv
  -- Parseval on `Vx.powerset`: `∑_{T ⊆ Vx} ĥ(insert x T)^2 = (1 / 2^{|Vx|}) ∑_{A ⊆ Vx} Dx(A)^2 = b`
  have hparseval_Vx : ∑ T ∈ Vx.powerset, (walshCoeff h (insert x T)) ^ 2 = b := by
    have hsq_eq : ∀ A ∈ Vx.powerset, (Dx A) ^ 2 = Dx A := by
      intro A hA; rcases hDx_01 A hA with h0 | h1
      · simp [h0]
      · simp [h1]
    have hpow_ne : (2 : ℝ) ^ Vx.card ≠ 0 := by positivity
    rw [hb_eq, ← Finset.sum_congr rfl hsq_eq]
    have hexp : ∑ A ∈ Vx.powerset, (Dx A) ^ 2 =
        (2 : ℝ) ^ Vx.card * ∑ T ∈ Vx.powerset, (walshCoeff h (insert x T)) ^ 2 := by
      have h1 : ∀ A ∈ Vx.powerset,
          (Dx A) ^ 2 = ∑ T₁ ∈ Vx.powerset, ∑ T₂ ∈ Vx.powerset,
            (walshCoeff h (insert x T₁) * walshCoeff h (insert x T₂)) *
              walshChar (symmDiff T₁ T₂) A := by
        intro A hA
        rw [hDx_walsh A hA, neg_sq, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T₂ _ => ?_
        rw [walshChar_symmDiff_left]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∀ T₁ ∈ Vx.powerset,
          ∑ A ∈ Vx.powerset, ∑ T₂ ∈ Vx.powerset,
              (walshCoeff h (insert x T₁) * walshCoeff h (insert x T₂)) *
                walshChar (symmDiff T₁ T₂) A =
            (2 : ℝ) ^ Vx.card * (walshCoeff h (insert x T₁)) ^ 2 := by
        intro T₁ hT₁
        rw [Finset.sum_comm]
        have h3 : ∀ T₂ ∈ Vx.powerset,
            ∑ A ∈ Vx.powerset,
                (walshCoeff h (insert x T₁) * walshCoeff h (insert x T₂)) *
                  walshChar (symmDiff T₁ T₂) A =
              if T₂ = T₁ then (2 : ℝ) ^ Vx.card * (walshCoeff h (insert x T₁)) ^ 2 else 0 := by
          intro T₂ hT₂
          rw [← Finset.mul_sum]
          have hch : ∑ A ∈ Vx.powerset, walshChar (symmDiff T₁ T₂) A =
              if T₂ = T₁ then (2 : ℝ) ^ Vx.card else 0 := by
            have hcomm : ∑ A ∈ Vx.powerset, walshChar (symmDiff T₁ T₂) A =
                ∑ A ∈ Vx.powerset, walshChar A (symmDiff T₁ T₂) :=
              Finset.sum_congr rfl fun A _ => walshChar_comm _ A
            rw [hcomm, sum_walshChar_powerset]
            have hsd_sub : symmDiff T₁ T₂ ⊆ Vx := by
              intro y hy
              rcases Finset.mem_symmDiff.mp hy with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact Finset.mem_powerset.mp hT₁ h1
              · exact Finset.mem_powerset.mp hT₂ h2
            have hd_iff : Disjoint Vx (symmDiff T₁ T₂) ↔ T₂ = T₁ := by
              constructor
              · intro hd
                have hemp : symmDiff T₁ T₂ = ∅ := by
                  ext y; simp only [Finset.notMem_empty, iff_false]
                  intro hy; exact Finset.disjoint_left.mp hd (hsd_sub hy) hy
                exact (symmDiff_eq_bot.mp hemp).symm
              · rintro rfl; simp
            by_cases heq : T₂ = T₁
            · simp [heq]
            · have hD : ¬ Disjoint Vx (symmDiff T₁ T₂) := fun h => heq (hd_iff.mp h)
              simp [heq, hD]
          rw [hch]
          split_ifs with heq
          · subst heq; ring
          · ring
        rw [Finset.sum_congr rfl h3]
        simp [hT₁]
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
    rw [hexp]
    field_simp [hpow_ne]
  -- Extract `T = ∅` (which gives `b^2`) and note oddness kills `|insert x T| = 2`
  have hodd : ∀ A : Finset V, h Aᶜ = -h A := by
    intro A; unfold h signOf
    by_cases hA : A ∈ U
    · simp [hA, (hSD A).mp hA]
    · have hAc : Aᶜ ∈ U := by by_contra h'; exact hA ((hSD A).mpr h')
      simp [hA, hAc]
  have hrest : ∑ T ∈ Vx.powerset.erase ∅, (walshCoeff h (insert x T)) ^ 2 = b * (1 - b) := by
    have h0mem : (∅ : Finset V) ∈ Vx.powerset := Finset.empty_mem_powerset Vx
    have hsplit := Finset.add_sum_erase Vx.powerset (fun T => (walshCoeff h (insert x T)) ^ 2) h0mem
    have h0eq : (walshCoeff h (insert x ∅)) ^ 2 = b ^ 2 := by
      have : insert x (∅ : Finset V) = {x} := rfl
      rw [this]; dsimp [b]; ring
    linarith
  have hfinal_eq :
      ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => x ∈ S ∧ 3 ≤ S.card),
        (walshCoeff h S) ^ 2 =
      ∑ T ∈ Vx.powerset.erase ∅, (walshCoeff h (insert x T)) ^ 2 := by
    have hinj : Set.InjOn (insert x) ((Vx.powerset.erase ∅) : Set (Finset V)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      have h1 : x ∉ T₁ := fun h' =>
        (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_erase.mp hT₁).2 h')).1 rfl
      have h2 : x ∉ T₂ := fun h' =>
        (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_erase.mp hT₂).2 h')).1 rfl
      ext y
      by_cases hy : y = x
      · subst hy; exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
      · have := congrArg (fun s => y ∈ s) heq
        simpa [Finset.mem_insert, hy] using this
    rw [← Finset.sum_image (f := fun S => (walshCoeff h S) ^ 2) hinj]
    have hsub : (Finset.univ : Finset (Finset V)).filter (fun S => x ∈ S ∧ 3 ≤ S.card) ⊆
        (Vx.powerset.erase ∅).image (insert x) := by
      intro S hS
      have hxS : x ∈ S := (Finset.mem_filter.mp hS).2.1
      have hSc : 3 ≤ S.card := (Finset.mem_filter.mp hS).2.2
      refine Finset.mem_image.mpr ⟨S.erase x, Finset.mem_erase.mpr ⟨?_, ?_⟩, Finset.insert_erase hxS⟩
      · intro heq
        have hc := congrArg Finset.card heq
        rw [Finset.card_erase_of_mem hxS, Finset.card_empty] at hc; omega
      · refine Finset.mem_powerset.mpr fun y hy =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ y⟩
    refine Finset.sum_subset hsub fun S hSimg hSnot => ?_
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hSimg
    have hTne : T ≠ ∅ := (Finset.mem_erase.mp hT).1
    have hxT : x ∉ T := fun h' =>
      (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_erase.mp hT).2 h')).1 rfl
    have hcard_ge2 : 2 ≤ (insert x T).card := by
      rw [Finset.card_insert_of_notMem hxT]
      have : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hTne)
      omega
    have hcard_lt3 : (insert x T).card < 3 := by
      by_contra hge3
      exact hSnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self x T, by omega⟩)
    have hcard2 : (insert x T).card = 2 := by omega
    have h0 := walshCoeff_eq_zero_of_even h hodd (by rw [hcard2]; exact even_two)
    simp [h0]
  exact ⟨hb_bounds.1, hb_bounds.2, hfinal_eq.trans hrest⟩

/-! ## Proposition 4.3 Part 2: Cosine-chord inequality and `1/4` cutoff -/

/-- For `z ∈ [0, 1]`, `1/4 ≤ z^2 + cos(π z) / π`. -/
lemma cosine_chord_unit_interval {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (1 / 4 : ℝ) ≤ z ^ 2 + Real.cos (Real.pi * z) / Real.pi := by
  let φ : ℝ → ℝ := fun t => t ^ 2 + Real.cos (Real.pi * t) / Real.pi
  have hderiv : ∀ t : ℝ, HasDerivAt φ (2 * t - Real.sin (Real.pi * t)) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h2 : HasDerivAt (fun u : ℝ => Real.pi * u) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have h3 : HasDerivAt (fun u : ℝ => Real.cos (Real.pi * u)) (-Real.sin (Real.pi * t) * Real.pi) t :=
      (Real.hasDerivAt_cos (Real.pi * t)).comp t h2
    have h4 : HasDerivAt (fun u : ℝ => Real.cos (Real.pi * u) / Real.pi)
        ((-Real.sin (Real.pi * t) * Real.pi) / Real.pi) t := h3.div_const Real.pi
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have h4' : HasDerivAt (fun u : ℝ => Real.cos (Real.pi * u) / Real.pi) (-Real.sin (Real.pi * t)) t := by
      convert h4 using 1
      field_simp [hpi]
    have hsum : HasDerivAt (fun u : ℝ => u ^ 2 + Real.cos (Real.pi * u) / Real.pi)
        (2 * t + -Real.sin (Real.pi * t)) t := h1.add h4'
    simpa [φ, sub_eq_add_neg] using hsum
  have hhalf : φ (1 / 2) = 1 / 4 := by
    dsimp [φ]
    have : Real.pi * (1 / 2) = Real.pi / 2 := by ring
    rw [this, Real.cos_pi_div_two]
    norm_num
  have hcont : Continuous φ := by
    refine Continuous.add (continuous_pow 2) ?_
    exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).div_const Real.pi
  by_cases hz : z ≤ 1 / 2
  · have hanti : AntitoneOn φ (Set.Icc 0 (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2)) hcont.continuousOn
        (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t).deriv]
      have hsin := Real.mul_le_sin (x := Real.pi * t)
        (mul_nonneg (le_of_lt Real.pi_pos) (le_of_lt ht.1))
        (by nlinarith [Real.pi_pos, ht.2])
      have h2t : 2 / Real.pi * (Real.pi * t) = 2 * t := by
        field_simp [ne_of_gt Real.pi_pos]
      linarith
    have hge := hanti ⟨hz0, hz⟩ ⟨by norm_num, le_refl _⟩ hz
    linarith
  · have hmono : MonotoneOn φ (Set.Icc (1 / 2) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2) 1) hcont.continuousOn
        (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t).deriv]
      have hsin1 := Real.sin_le_one (Real.pi * t)
      linarith [ht.1]
    have hge := hmono ⟨le_refl _, by norm_num⟩ ⟨by linarith, hz1⟩ (by linarith)
    linarith

/-- For every real `y` and sign `ε ∈ {-1, 1}`,
`1/4 + cos(π y) / π ≤ (y - ε)^2`. -/
lemma cosine_chord_global (y ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    (1 / 4 : ℝ) + Real.cos (Real.pi * y) / Real.pi ≤ (y - ε) ^ 2 := by
  let m : ℤ := round ((y - 1) / 2)
  let δ : ℝ := y - (2 * (m : ℝ) + 1)
  let z : ℝ := |δ|
  have hround : |(y - 1) / 2 - (m : ℝ)| ≤ 1 / 2 := abs_sub_round ((y - 1) / 2)
  have hz0 : 0 ≤ z := abs_nonneg δ
  have hz1 : z ≤ 1 := by
    have hδ : δ = 2 * ((y - 1) / 2 - (m : ℝ)) := by dsimp [δ]; ring
    dsimp [z]
    rw [hδ, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hcos : Real.cos (Real.pi * y) = -Real.cos (Real.pi * z) := by
    have hy : Real.pi * y = Real.pi * δ + Real.pi + (m : ℝ) * (2 * Real.pi) := by
      dsimp [δ]; ring
    rw [hy, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
    congr 1
    dsimp [z]
    rcases le_or_gt 0 δ with hnn | hneg
    · rw [abs_of_nonneg hnn]
    · rw [abs_of_neg hneg, mul_neg, Real.cos_neg]
  have hdist : z ≤ |y - ε| := by
    dsimp [z, δ]
    rcases hε with rfl | rfl
    · have h0 : |(y - 1) / 2 - (m : ℝ)| ≤ |(y - 1) / 2 - ((0 : ℤ) : ℝ)| :=
        round_le ((y - 1) / 2) 0
      have h1 : |y - (2 * (m : ℝ) + 1)| = 2 * |(y - 1) / 2 - (m : ℝ)| := by
        rw [show y - (2 * (m : ℝ) + 1) = 2 * ((y - 1) / 2 - (m : ℝ)) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h2 : |y - 1| = 2 * |(y - 1) / 2 - ((0 : ℤ) : ℝ)| := by
        conv_lhs => rw [show y - 1 = 2 * ((y - 1) / 2 - ((0 : ℤ) : ℝ)) by push_cast; ring]
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [h1, h2]
      linarith
    · have h0 : |(y - 1) / 2 - (m : ℝ)| ≤ |(y - 1) / 2 - ((-1 : ℤ) : ℝ)| :=
        round_le ((y - 1) / 2) (-1)
      have h1 : |y - (2 * (m : ℝ) + 1)| = 2 * |(y - 1) / 2 - (m : ℝ)| := by
        rw [show y - (2 * (m : ℝ) + 1) = 2 * ((y - 1) / 2 - (m : ℝ)) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h2 : |y - (-1)| = 2 * |(y - 1) / 2 - ((-1 : ℤ) : ℝ)| := by
        conv_lhs => rw [show y - (-1) = 2 * ((y - 1) / 2 - ((-1 : ℤ) : ℝ)) by push_cast; ring]
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [h1, h2]
      linarith
  have hsq : z ^ 2 ≤ (y - ε) ^ 2 := by
    have : |z| ≤ |y - ε| := by rwa [abs_of_nonneg hz0]
    exact sq_le_sq.mpr this
  have hunit := cosine_chord_unit_interval hz0 hz1
  rw [hcos, neg_div]
  linarith

/-- Cosine product identity over the Boolean cube:
`∑_{A ⊆ S} cos(θ + ∑_{i ∈ S} a_i χ_{i}(A)) = 2^{|S|} cos θ ∏_{i ∈ S} cos(a_i)`. -/
lemma sum_cos_linear_powerset {V : Type u} [DecidableEq V]
    (S : Finset V) (a : V → ℝ) :
    ∀ θ : ℝ,
      ∑ A ∈ S.powerset, Real.cos (θ + ∑ i ∈ S, a i * (if i ∈ A then (-1 : ℝ) else 1)) =
        (2 : ℝ) ^ S.card * Real.cos θ * ∏ i ∈ S, Real.cos (a i) := by
  induction S using Finset.induction_on with
  | empty =>
    intro θ; simp
  | @insert x S hx ih =>
    intro θ
    have hsplit : (insert x S).powerset = S.powerset ∪ S.powerset.image (insert x) :=
      Finset.powerset_insert S x
    have hdisj : Disjoint S.powerset (S.powerset.image (insert x)) := by
      rw [Finset.disjoint_left]; intro A h1 h2
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp h2
      exact hx (Finset.mem_powerset.mp h1 (Finset.mem_insert_self x T))
    have hinj : Set.InjOn (insert x) (S.powerset : Set (Finset V)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      have h1 : x ∉ T₁ := fun h => hx (Finset.mem_powerset.mp hT₁ h)
      have h2 : x ∉ T₂ := fun h => hx (Finset.mem_powerset.mp hT₂ h)
      ext y
      by_cases hy : y = x
      · subst hy; exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
      · have := congrArg (fun s => y ∈ s) heq
        simpa [Finset.mem_insert, hy] using this
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hsum1 :
        ∑ A ∈ S.powerset,
          Real.cos (θ + ∑ i ∈ insert x S, a i * (if i ∈ A then (-1 : ℝ) else 1)) =
        ∑ A ∈ S.powerset,
          Real.cos ((θ + a x) + ∑ i ∈ S, a i * (if i ∈ A then (-1 : ℝ) else 1)) := by
      refine Finset.sum_congr rfl fun A hA => ?_
      have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
      rw [Finset.sum_insert hx]
      simp only [hxA, ite_false]
      congr 1; ring
    have hsum2 :
        ∑ A ∈ S.powerset,
          Real.cos (θ + ∑ i ∈ insert x S, a i * (if i ∈ insert x A then (-1 : ℝ) else 1)) =
        ∑ A ∈ S.powerset,
          Real.cos ((θ - a x) + ∑ i ∈ S, a i * (if i ∈ A then (-1 : ℝ) else 1)) := by
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_insert hx]
      simp only [Finset.mem_insert_self, ite_true]
      have hsub : ∑ i ∈ S, a i * (if i ∈ insert x A then (-1 : ℝ) else 1) =
          ∑ i ∈ S, a i * (if i ∈ A then (-1 : ℝ) else 1) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hix : i ≠ x := fun h => hx (h ▸ hi)
        simp [Finset.mem_insert, hix]
      rw [hsub]
      congr 1; ring
    rw [hsum1, hsum2, ih (θ + a x), ih (θ - a x), Finset.card_insert_of_notMem hx,
      Finset.prod_insert hx, pow_succ']
    have hcos_sum : Real.cos (θ + a x) + Real.cos (θ - a x) = 2 * Real.cos θ * Real.cos (a x) := by
      rw [Real.cos_add, Real.cos_sub]; ring
    calc
      (2 : ℝ) ^ S.card * Real.cos (θ + a x) * ∏ i ∈ S, Real.cos (a i) +
          (2 : ℝ) ^ S.card * Real.cos (θ - a x) * ∏ i ∈ S, Real.cos (a i)
        = (2 : ℝ) ^ S.card * (Real.cos (θ + a x) + Real.cos (θ - a x)) *
            ∏ i ∈ S, Real.cos (a i) := by ring
      _ = 2 * (2 : ℝ) ^ S.card * Real.cos θ * (Real.cos (a x) * ∏ i ∈ S, Real.cos (a i)) := by
            rw [hcos_sum]; ring

lemma walshCoeff_linear {V : Type u} [Fintype V] [DecidableEq V]
    (a : V → ℝ) (T : Finset V) :
    walshCoeff (fun A => ∑ i : V, a i * walshChar {i} A) T =
      if h : ∃ i : V, T = {i} then a h.choose else 0 := by
  unfold walshCoeff
  have hpow : (2 : ℝ) ^ Fintype.card V ≠ 0 := by positivity
  have hswap : ∑ A : Finset V, (∑ i : V, a i * walshChar {i} A) * walshChar T A =
      ∑ i : V, a i * (if ({i} : Finset V) = T then (2 : ℝ) ^ Fintype.card V else 0) := by
    calc
      ∑ A : Finset V, (∑ i : V, a i * walshChar {i} A) * walshChar T A
        = ∑ A : Finset V, ∑ i : V, a i * (walshChar {i} A * walshChar T A) := by
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : V, a i * ∑ A : Finset V, walshChar {i} A * walshChar T A := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      _ = ∑ i : V, a i * (if ({i} : Finset V) = T then (2 : ℝ) ^ Fintype.card V else 0) := by
            refine Finset.sum_congr rfl fun i _ => by rw [sum_walshChar_mul]
  rw [hswap]
  by_cases hex : ∃ i : V, T = {i}
  · simp only [hex, dite_true]
    let j₀ : V := hex.choose
    have hj₀ : T = {j₀} := hex.choose_spec
    have hsum : ∑ i : V, a i * (if ({i} : Finset V) = T then (2 : ℝ) ^ Fintype.card V else 0) =
        a j₀ * (2 : ℝ) ^ Fintype.card V := by
      have hterm : ∀ i : V,
          a i * (if ({i} : Finset V) = T then (2 : ℝ) ^ Fintype.card V else 0) =
            if i = j₀ then a i * (2 : ℝ) ^ Fintype.card V else 0 := by
        intro i
        by_cases hi : i = j₀
        · simp [hj₀, hi]
        · have hne : ({i} : Finset V) ≠ {j₀} := fun heq => hi (Finset.singleton_inj.mp heq)
          simp [hj₀, hi, hne]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      simp
    rw [hsum]
    field_simp [hpow]
    rfl
  · simp only [hex, dite_false]
    have hsum : ∑ i : V, a i * (if ({i} : Finset V) = T then (2 : ℝ) ^ Fintype.card V else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : ({i} : Finset V) ≠ T := fun h => hex ⟨i, h.symm⟩
      simp [hne]
    rw [hsum, mul_zero]

lemma walshCoeff_sub {V : Type u} [Fintype V] [DecidableEq V]
    (f g : Finset V → ℝ) (T : Finset V) :
    walshCoeff (fun A => f A - g A) T = walshCoeff f T - walshCoeff g T := by
  unfold walshCoeff
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun A _ => by ring

/-! ## Proof of Proposition 4.3 -/

/-- **Proposition 4.3**: Centered Boolean derivative variance, deletion bound Eq. (4.2),
odd Boolean `1/4` cutoff, and `Maj_3` sharpness. -/
theorem proposition4_3_boolean : Proposition4_3_BooleanStmt.{u} := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Centered completion bounds
    intro V _ _ D I μ r x hD hμ hr h2r hItr hI K S U h b t τ γ
    have hBint : IsIntersecting (I \ starAt I x) := fun A hA B hB =>
      hI A (Finset.mem_sdiff.mp hA).1 B (Finset.mem_sdiff.mp hB).1
    have hUup : IsUpset U := centeredUpset_isUpset hBint x
    have hUSD : IsSelfDual U := centeredUpset_isSelfDual (I \ starAt I x) x
    obtain ⟨hb0, hb1, hderiv⟩ := centered_derivative_variance U hUup hUSD x
    have hτ_ge : b * (1 - b) ≤ τ := by
      rw [← hderiv]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
      intro T hT
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ T, (Finset.mem_filter.mp hT).2.2⟩
    have hbt_eq : b * (1 - b) = b / (1 + b) * t := by
      dsimp only [t]
      have h1b : 1 + b ≠ 0 := by linarith
      field_simp [h1b]; ring
    -- Deletion bound: apply Lemma 2.1 to `K' = K.filter (fun A => x ∉ A)`
    let K' := K.filter (fun A => x ∉ A)
    have hK'her : IsHereditary K' := by
      intro A B hB hAB
      have hBK := (Finset.mem_filter.mp hB).1
      have hxB := (Finset.mem_filter.mp hB).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hD (Finset.mem_filter.mp hBK).1 hAB,
        le_trans (Finset.card_le_card hAB) (Finset.mem_filter.mp hBK).2⟩, fun hxA => hxB (hAB hxA)⟩
    have hBsub : I \ starAt I x ⊆ U ∩ K' := by
      intro A hA
      have hAI := (Finset.mem_sdiff.mp hA).1
      have hxA : x ∉ A := fun hx => (Finset.mem_sdiff.mp hA).2 (Finset.mem_filter.mpr ⟨hAI, hx⟩)
      exact Finset.mem_inter.mpr ⟨subset_centeredUpset hI x hAI,
        Finset.mem_filter.mpr ⟨hItr hAI, hxA⟩⟩
    have htr := trace_lower_bound U K' hUup hUSD hK'her
    have hB_le_tr : ((I \ starAt I x).card : ℝ) ≤
        (1 / 2 : ℝ) * ∑ T : Finset V, (collisionCount K' T : ℝ) * (walshCoeff h T) ^ 2 :=
      le_trans (Nat.cast_le.mpr (Finset.card_le_card hBsub)) htr
    have hodd : ∀ A : Finset V, h Aᶜ = -h A := by
      intro A; dsimp [h, signOf]
      by_cases hA : A ∈ U
      · simp [hA, (hUSD A).mp hA]
      · have hAc : Aᶜ ∈ U := by by_contra h'; exact hA ((hUSD A).mpr h')
        simp [hA, hAc]
    have hpm : ∀ A : Finset V, h A = 1 ∨ h A = -1 := by
      intro A; dsimp [h, signOf]; split_ifs <;> simp
    have hN_zero_x : ∀ T : Finset V, x ∈ T → collisionCount K' T = 0 := by
      intro T hxT
      unfold collisionCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro A hAK' hsd
      have hxA : x ∉ A := (Finset.mem_filter.mp hAK').2
      have hxsd : x ∈ symmDiff A T := Finset.mem_symmDiff.mpr (Or.inr ⟨hxT, hxA⟩)
      exact (Finset.mem_filter.mp hsd).2 hxsd
    have hN_mono : ∀ T : Finset V, collisionCount K' T ≤ collisionCount K T := by
      intro T
      refine Finset.card_le_card fun A hA => ?_
      have h1 := Finset.mem_filter.mp hA
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1.1).1, (Finset.mem_filter.mp h1.2).1⟩
    have hprop42 := proposition4_2_collisions.1 D μ r hD hμ hr h2r
    -- Bound each term in `∑_T N_{K'}(T) * ĥ(T)^2`
    let S1 := (Finset.univ : Finset (Finset V)).filter (fun T => T.card = 1 ∧ x ∉ T)
    let S3 := (Finset.univ : Finset (Finset V)).filter (fun T => 3 ≤ T.card ∧ x ∉ T)
    have hterm_ub : ∀ T : Finset V,
        (collisionCount K' T : ℝ) * (walshCoeff h T) ^ 2 ≤
          (if T ∈ S1 then 2 * (S : ℝ) else if T ∈ S3 then 2 * γ * (S : ℝ) else 0) *
            (walshCoeff h T) ^ 2 := by
      intro T
      by_cases hxT : x ∈ T
      · have h0 := hN_zero_x T hxT
        have hnot1 : T ∉ S1 := fun h1 => (Finset.mem_filter.mp h1).2.2 hxT
        have hnot3 : T ∉ S3 := fun h3 => (Finset.mem_filter.mp h3).2.2 hxT
        simp [h0, hnot1, hnot3]
      · by_cases hc1 : T.card = 1
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1
          have hmem1 : ({i} : Finset V) ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hxT⟩
          simp only [hmem1, ite_true]
          have hle1 : collisionCount K' {i} ≤ 2 * (starAt K i).card := by
            rw [← hprop42.2.1 i]; exact hN_mono {i}
          have hleS : (starAt K i).card ≤ S := by
            by_cases hi : i ∈ support D
            · exact Finset.le_sup (f := fun v => (starAt K v).card) hi
            · have hemp : starAt K i = ∅ := by
                ext A; simp only [starAt, K, truncation, Finset.mem_filter, Finset.notMem_empty, iff_false]
                rintro ⟨⟨hAD, _⟩, hiA⟩; exact hi (Finset.mem_biUnion.mpr ⟨A, hAD, hiA⟩)
              rw [hemp, Finset.card_empty]; exact Nat.zero_le _
          have hleR : (collisionCount K' {i} : ℝ) ≤ 2 * (S : ℝ) := by
            exact_mod_cast le_trans hle1 (Nat.mul_le_mul_left 2 hleS)
          exact mul_le_mul_of_nonneg_right hleR (sq_nonneg _)
        · by_cases hc3 : 3 ≤ T.card
          · have hnot1 : T ∉ S1 := fun h1 => hc1 (Finset.mem_filter.mp h1).2.1
            have hmem3 : T ∈ S3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc3, hxT⟩
            simp only [hnot1, hmem3, ite_false, ite_true]
            have hleR : (collisionCount K' T : ℝ) ≤ 2 * γ * (S : ℝ) :=
              le_trans (Nat.cast_le.mpr (hN_mono T)) (hprop42.2.2 T hc3)
            exact mul_le_mul_of_nonneg_right hleR (sq_nonneg _)
          · have hev : Even T.card := by
              have hlt : T.card = 0 ∨ T.card = 2 := by omega
              rcases hlt with h0 | h2
              · simp [h0]
              · simp [h2]
            have h0 := walshCoeff_eq_zero_of_even h hodd hev
            simp [h0]
    -- Compute masses of `S1` and `S3`
    have hmass_S3 : ∑ T ∈ S3, (walshCoeff h T) ^ 2 = τ - b * (1 - b) := by
      let S3x := (Finset.univ : Finset (Finset V)).filter (fun T => x ∈ T ∧ 3 ≤ T.card)
      have hu : (Finset.univ : Finset (Finset V)).filter (fun T => 3 ≤ T.card) = S3 ∪ S3x := by
        ext T; simp only [S3, S3x, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hd : Disjoint S3 S3x := by
        rw [Finset.disjoint_left]; intro T h1 h2
        exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.1
      have hsum : τ = ∑ T ∈ S3, (walshCoeff h T) ^ 2 + ∑ T ∈ S3x, (walshCoeff h T) ^ 2 := by
        dsimp only [τ]; rw [hu, Finset.sum_union hd]
      linarith
    have hmass_S1 : ∑ T ∈ S1, (walshCoeff h T) ^ 2 = t - τ := by
      have hparseval := walsh_parseval_sign h hpm
      let AllOdd := insert ({x} : Finset V) (S1 ∪ (Finset.univ : Finset (Finset V)).filter (fun T => 3 ≤ T.card))
      have hsum_all : ∑ T : Finset V, (walshCoeff h T) ^ 2 = ∑ T ∈ AllOdd, (walshCoeff h T) ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ AllOdd) fun T _ hTnot => ?_
        have hne_x : T ≠ {x} := fun heq => hTnot (Finset.mem_insert.mpr (Or.inl heq))
        have hlt3 : T.card < 3 := by
          by_contra hge3
          exact hTnot (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ T, by omega⟩)))
        have hne1 : T.card ≠ 1 := by
          intro hc1
          by_cases hxT : x ∈ T
          · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hc1
            have : x = y := Finset.mem_singleton.mp hxT
            exact hne_x (by subst this; rfl)
          · exact hTnot (Finset.mem_insert_of_mem
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hc1, hxT⟩)))
        have hev : Even T.card := by
          have : T.card = 0 ∨ T.card = 2 := by omega
          rcases this with h0 | h2
          · simp [h0]
          · simp [h2]
        simp [walshCoeff_eq_zero_of_even h hodd hev]
      have hxnot : ({x} : Finset V) ∉ S1 ∪ (Finset.univ : Finset (Finset V)).filter (fun T => 3 ≤ T.card) := by
        intro hmem
        rcases Finset.mem_union.mp hmem with h1 | h3
        · exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_singleton_self x)
        · have := (Finset.mem_filter.mp h3).2; rw [Finset.card_singleton] at this; omega
      have hd13 : Disjoint S1 ((Finset.univ : Finset (Finset V)).filter (fun T => 3 ≤ T.card)) := by
        rw [Finset.disjoint_left]; intro T h1 h3
        have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h3).2; omega
      rw [hsum_all] at hparseval
      dsimp only [AllOdd] at hparseval
      rw [Finset.sum_insert hxnot, Finset.sum_union hd13] at hparseval
      have hbx : (walshCoeff h {x}) ^ 2 = b ^ 2 := by dsimp [b]; ring
      dsimp only [t, τ] at hparseval ⊢
      linarith
    have hd_S13 : Disjoint S1 S3 := by
      rw [Finset.disjoint_left]; intro T h1 h3
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h3).2.1; omega
    have hsum_split :
        ∑ T : Finset V,
          (if T ∈ S1 then 2 * (S : ℝ) else if T ∈ S3 then 2 * γ * (S : ℝ) else 0) *
            (walshCoeff h T) ^ 2 =
        2 * (S : ℝ) * ∑ T ∈ S1, (walshCoeff h T) ^ 2 +
          2 * γ * (S : ℝ) * ∑ T ∈ S3, (walshCoeff h T) ^ 2 := by
      have hrew : ∀ T : Finset V,
          (if T ∈ S1 then 2 * (S : ℝ) else if T ∈ S3 then 2 * γ * (S : ℝ) else 0) *
            (walshCoeff h T) ^ 2 =
          (if T ∈ S1 then 2 * (S : ℝ) * (walshCoeff h T) ^ 2 else 0) +
          (if T ∈ S3 then 2 * γ * (S : ℝ) * (walshCoeff h T) ^ 2 else 0) := by
        intro T
        by_cases h1 : T ∈ S1
        · have h3 : T ∉ S3 := Finset.disjoint_left.mp hd_S13 h1
          simp [h1, h3]
        · by_cases h3 : T ∈ S3 <;> simp [h1, h3]
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum]
      have hf1 : (Finset.univ : Finset (Finset V)).filter (fun T => T ∈ S1) = S1 := by
        ext T; simp
      have hf3 : (Finset.univ : Finset (Finset V)).filter (fun T => T ∈ S3) = S3 := by
        ext T; simp
      rw [hf1, hf3]
    have hdel1 : ((I \ starAt I x).card : ℝ) ≤ (t - (1 - γ) * τ - γ * b * (1 - b)) * (S : ℝ) := by
      calc
        ((I \ starAt I x).card : ℝ)
          ≤ (1 / 2 : ℝ) * ∑ T : Finset V, (collisionCount K' T : ℝ) * (walshCoeff h T) ^ 2 := hB_le_tr
        _ ≤ (1 / 2 : ℝ) * ∑ T : Finset V,
              (if T ∈ S1 then 2 * (S : ℝ) else if T ∈ S3 then 2 * γ * (S : ℝ) else 0) *
                (walshCoeff h T) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T _ => hterm_ub T) (by norm_num)
        _ = (S : ℝ) * (t - τ) + γ * (S : ℝ) * (τ - b * (1 - b)) := by
            rw [hsum_split, hmass_S1, hmass_S3]; ring
        _ = (t - (1 - γ) * τ - γ * b * (1 - b)) * (S : ℝ) := by ring
    have hdel2 : (t - (1 - γ) * τ - γ * b * (1 - b)) * (S : ℝ) ≤ (1 - b) * (S : ℝ) := by
      have hγle1 : γ ≤ 1 := gammaParam_le_one hr h2r
      have h1γ : 0 ≤ 1 - γ := by linarith
      have hcoeff : t - (1 - γ) * τ - γ * b * (1 - b) ≤ 1 - b := by
        dsimp only [t]
        nlinarith
      exact mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg S)
    exact ⟨hb0, hb1, hτ_ge, hbt_eq, hdel1, hdel2⟩
  · -- Part 2: Cosine-chord `1/4` cutoff for any odd Boolean sign function
    intro V _ _ h hpm hodd hτ_lt
    by_contra hnot
    push Not at hnot
    let a : V → ℝ := fun i => walshCoeff h {i}
    let g : Finset V → ℝ := fun A => ∑ i : V, a i * walshChar {i} A
    -- `E[(g - h)^2] = τ` via Parseval on `g - h`
    have hdiff_parseval :
        ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) * ∑ A : Finset V, (g A - h A) ^ 2 =
          ∑ T ∈ (Finset.univ : Finset (Finset V)).filter (fun T => 3 ≤ T.card),
            (walshCoeff h T) ^ 2 := by
      rw [← walsh_parseval (fun A => g A - h A)]
      have hcoeff_eq : ∀ T : Finset V,
          (walshCoeff (fun A => g A - h A) T) ^ 2 =
            if 3 ≤ T.card then (walshCoeff h T) ^ 2 else 0 := by
        intro T
        rw [walshCoeff_sub, walshCoeff_linear]
        by_cases hc3 : 3 ≤ T.card
        · have hnot1 : ¬ ∃ i : V, T = {i} := by
            rintro ⟨i, rfl⟩; rw [Finset.card_singleton] at hc3; omega
          simp [hc3, hnot1]
        · by_cases hc1 : T.card = 1
          · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1
            have hex : ∃ j : V, ({i} : Finset V) = {j} := ⟨i, rfl⟩
            have hch : hex.choose = i := (Finset.singleton_inj.mp hex.choose_spec).symm
            simp [a]
          · have hnot1 : ¬ ∃ i : V, T = {i} := by
              rintro ⟨i, rfl⟩; exact hc1 (Finset.card_singleton i)
            have hev : Even T.card := by
              have : T.card = 0 ∨ T.card = 2 := by omega
              rcases this with h0 | h2
              · simp [h0]
              · simp [h2]
            simp [hc3, hnot1, walshCoeff_eq_zero_of_even h hodd hev]
      simp_rw [hcoeff_eq]
      rw [← Finset.sum_filter]
    -- Pointwise lower bound `(g A - h A)^2 ≥ 1/4 + cos(π g A) / π`
    have havg_ge :
        (1 / 4 : ℝ) + (1 / Real.pi) * ∏ i : V, Real.cos (Real.pi * a i) ≤
          ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) * ∑ A : Finset V, (g A - h A) ^ 2 := by
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V := by positivity
      have hsum_ge :
          ∑ A : Finset V, ((1 / 4 : ℝ) + Real.cos (Real.pi * g A) / Real.pi) ≤
            ∑ A : Finset V, (g A - h A) ^ 2 :=
        Finset.sum_le_sum fun A _ => cosine_chord_global (g A) (h A) (hpm A)
      have hcos_avg :
          ∑ A : Finset V, Real.cos (Real.pi * g A) =
            (2 : ℝ) ^ Fintype.card V * ∏ i : V, Real.cos (Real.pi * a i) := by
        have h1 := sum_cos_linear_powerset (Finset.univ : Finset V) (fun i => Real.pi * a i) 0
        have huniv : (Finset.univ : Finset (Finset V)) = (Finset.univ : Finset V).powerset := by
          ext A; simp
        rw [← huniv, Real.cos_zero, mul_one, Finset.card_univ] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun A _ => ?_
        congr 1
        dsimp only [g]
        rw [zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hch : walshChar {i} A = if i ∈ A then (-1 : ℝ) else 1 := by
          unfold walshChar
          by_cases hi : i ∈ A
          · have : ({i} : Finset V) ∩ A = {i} := by ext y; simp [hi]
            simp [hi, this]
          · have : ({i} : Finset V) ∩ A = ∅ := by ext y; simp; rintro rfl; exact hi
            simp [hi, this]
        rw [hch]; ring
      have hlhs :
          ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
              ∑ A : Finset V, ((1 / 4 : ℝ) + Real.cos (Real.pi * g A) / Real.pi) =
            (1 / 4 : ℝ) + (1 / Real.pi) * ∏ i : V, Real.cos (Real.pi * a i) := by
        have hcos_div : ∑ A : Finset V, Real.cos (Real.pi * g A) / Real.pi =
            (∑ A : Finset V, Real.cos (Real.pi * g A)) / Real.pi := by
          simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
          Fintype.card_finset, hcos_div, hcos_avg]
        have hpow_ne : (2 : ℝ) ^ Fintype.card V ≠ 0 := ne_of_gt hpow_pos
        push_cast
        field_simp [hpow_ne, ne_of_gt Real.pi_pos]
      rw [← hlhs]
      exact mul_le_mul_of_nonneg_left hsum_ge (div_nonneg zero_le_one (le_of_lt hpow_pos))
    -- Every `|a i| ≤ 1/2` implies `cos(π a i) ≥ 0`, so product `≥ 0`, hence `1/4 ≤ τ`!
    have hprod_nn : 0 ≤ ∏ i : V, Real.cos (Real.pi * a i) := by
      refine Finset.prod_nonneg fun i _ => ?_
      have hi := abs_le.mp (hnot i)
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · nlinarith [Real.pi_pos, hi.1]
      · nlinarith [Real.pi_pos, hi.2]
    have h14_le : (1 / 4 : ℝ) ≤
        ∑ T ∈ (Finset.univ : Finset (Finset V)).filter (fun T => 3 ≤ T.card),
          (walshCoeff h T) ^ 2 := by
      rw [← hdiff_parseval]
      have hterm_nn : 0 ≤ (1 / Real.pi) * ∏ i : V, Real.cos (Real.pi * a i) :=
        mul_nonneg (div_nonneg zero_le_one (le_of_lt Real.pi_pos)) hprod_nn
      linarith
    linarith
  · -- Part 3: Sharpness via `Maj_3` on `Fin 3`
    let h : Finset (Fin 3) → ℝ := fun A => if 2 ≤ A.card then 1 else -1
    have hpm : ∀ A : Finset (Fin 3), h A = 1 ∨ h A = -1 := by
      intro A; dsimp [h]; split_ifs <;> simp
    have hodd : ∀ A : Finset (Fin 3), h Aᶜ = -h A := by
      intro A
      have hsum : Aᶜ.card + A.card = 3 := by
        simp [Fintype.card_fin]
      dsimp [h]
      by_cases hA : 2 ≤ A.card
      · have hAc : ¬ 2 ≤ Aᶜ.card := by omega
        simp [hA, hAc]
      · have hAc : 2 ≤ Aᶜ.card := by omega
        simp [hA, hAc]
    have hval_int : ∀ T : Finset (Fin 3),
        walshCoeff h T =
          (1 / 8 : ℝ) *
            ((∑ A : Finset (Fin 3),
              (if 2 ≤ A.card then (1 : ℤ) else -1) * (-1 : ℤ) ^ (T ∩ A).card : ℤ) : ℝ) := by
      intro T
      unfold walshCoeff walshChar
      have hcast :
          ∑ A : Finset (Fin 3), h A * (-1 : ℝ) ^ (T ∩ A).card =
            ((∑ A : Finset (Fin 3),
              (if 2 ≤ A.card then (1 : ℤ) else -1) * (-1 : ℤ) ^ (T ∩ A).card : ℤ) : ℝ) := by
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        dsimp [h]
        split_ifs <;> simp
      rw [hcast]
      norm_num
    have hcoeff_single : ∀ i : Fin 3, walshCoeff h {i} = -1 / 2 := by
      intro i
      rw [hval_int]
      have hint : ∑ A : Finset (Fin 3),
          (if 2 ≤ A.card then (1 : ℤ) else -1) * (-1 : ℤ) ^ (({i} : Finset (Fin 3)) ∩ A).card = -4 := by
        fin_cases i <;> decide
      rw [hint]; norm_num
    have hcoeff_univ : walshCoeff h Finset.univ = 1 / 2 := by
      rw [hval_int]
      have hint : ∑ A : Finset (Fin 3),
          (if 2 ≤ A.card then (1 : ℤ) else -1) * (-1 : ℤ) ^ ((Finset.univ : Finset (Fin 3)) ∩ A).card = 4 := by
        decide
      rw [hint]; norm_num
    refine ⟨hpm, hodd, ?_, ?_⟩
    · intro i; rw [hcoeff_single i]; norm_num
    · have hfilt : (Finset.univ : Finset (Finset (Fin 3))).filter (fun T => 3 ≤ T.card) =
          {Finset.univ} := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h3
          exact Finset.eq_univ_of_card T (le_antisymm (by simpa using Finset.card_le_univ T) h3)
        · rintro rfl; simp
      rw [hfilt, Finset.sum_singleton, hcoeff_univ]
      norm_num

end HereditaryEKR.BoolCollisions

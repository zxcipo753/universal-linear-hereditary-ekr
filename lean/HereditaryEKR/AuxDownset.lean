module

public import HereditaryEKR.SpecGate
public import HereditaryEKR.WalshTrace
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Section 3: Auxiliary Downset, Extension Balance, and Discount Bound (Lemmas 3.1–3.2)

Formalizes:
- Facet superset existence and properties of `auxDownset D I r`;
- Centered self-dual completion `centeredUpset` and rank-decomposed balance Eq. (3.2);
- Double-counting extension inequalities Eqs. (3.3)–(3.4) and their ratio & binomial
  telescopes (Eq. (3.5));
- **Lemma 3.1** (`lemma3_1_gate`) and **Lemma 3.2** (`lemma3_2_discount`).
-/

namespace HereditaryEKR.AuxDownset

open scoped BigOperators
open HereditaryEKR.SpecGate
open HereditaryEKR.WalshTrace

universe u

/-! ## Basic properties of facets, supports, and auxiliary downsets -/

/-- Every member of a finite family `D` is contained in some facet of `D`. -/
lemma exists_facet_superset {V : Type u} [DecidableEq V]
    {D : Finset (Finset V)} {A : Finset V} (hAD : A ∈ D) :
    ∃ F : Finset V, IsFacet D F ∧ A ⊆ F := by
  let S := D.filter (fun B => A ⊆ B)
  have hSne : S.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨hAD, Finset.Subset.refl A⟩⟩
  obtain ⟨F, hFS, hmax⟩ := Finset.exists_max_image S Finset.card hSne
  have hFD : F ∈ D := (Finset.mem_filter.mp hFS).1
  have hAF : A ⊆ F := (Finset.mem_filter.mp hFS).2
  refine ⟨F, ⟨hFD, fun B hBD hFB => ?_⟩, hAF⟩
  have hBS : B ∈ S := Finset.mem_filter.mpr ⟨hBD, Finset.Subset.trans hAF hFB⟩
  exact Finset.eq_of_subset_of_card_le hFB (hmax B hBS) |>.symm

/-- Every element of `support D` belongs to some facet of `D`. -/
lemma exists_facet_mem {V : Type u} [DecidableEq V]
    {D : Finset (Finset V)} {x : V} (hx : x ∈ support D) :
    ∃ F : Finset V, IsFacet D F ∧ x ∈ F := by
  obtain ⟨A, hAD, hxA⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨F, hF, hAF⟩ := exists_facet_superset hAD
  exact ⟨F, hF, hAF hxA⟩

lemma subset_support_of_mem {V : Type u} [DecidableEq V]
    {D : Finset (Finset V)} {A : Finset V} (hAD : A ∈ D) :
    A ⊆ support D := by
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨A, hAD, hx⟩

lemma singleton_mem_of_mem_support {V : Type u} [DecidableEq V]
    {D : Finset (Finset V)} (hD : IsHereditary D) {x : V} (hx : x ∈ support D) :
    {x} ∈ D := by
  obtain ⟨A, hAD, hxA⟩ := Finset.mem_biUnion.mp hx
  exact hD hAD (Finset.singleton_subset_iff.mpr hxA)

lemma auxDownset_isHereditary {V : Type u} [DecidableEq V]
    {D I : Finset (Finset V)} (hD : IsHereditary D) (r : ℕ) :
    IsHereditary (auxDownset D I r) := by
  intro A B hBL hAB
  unfold auxDownset at hBL ⊢
  rcases Finset.mem_union.mp hBL with hBtr | hBtop
  · have hBD : B ∈ D := (Finset.mem_filter.mp hBtr).1
    have hBcard : B.card ≤ r := (Finset.mem_filter.mp hBtr).2
    exact Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hD hBD hAB, le_trans (Finset.card_le_card hAB) hBcard⟩)
  · have hBlvl : B ∈ level D (r + 1) := (Finset.mem_filter.mp hBtop).1
    have hBD : B ∈ D := (Finset.mem_filter.mp hBlvl).1
    have hBcard : B.card = r + 1 := (Finset.mem_filter.mp hBlvl).2
    by_cases hAcard : A.card ≤ r
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hD hBD hAB, hAcard⟩)
    · have hle : B.card ≤ A.card := by omega
      have heq : A = B := Finset.eq_of_subset_of_card_le hAB hle
      subst heq
      exact Finset.mem_union_right _ hBtop

lemma auxDownset_subset {V : Type u} [DecidableEq V]
    (D I : Finset (Finset V)) (r : ℕ) :
    auxDownset D I r ⊆ D := by
  intro A hA
  rcases Finset.mem_union.mp hA with htr | htop
  · exact (Finset.mem_filter.mp htr).1
  · exact (Finset.mem_filter.mp (Finset.mem_filter.mp htop).1).1

lemma exists_maxStar_center {V : Type u} [DecidableEq V]
    {V₀ : Finset V} (hV₀ : V₀.Nonempty) (F : Finset (Finset V)) :
    ∃ x ∈ V₀, (starAt F x).card = maxStarSize V₀ F := by
  obtain ⟨x, hxV₀, hmax⟩ := Finset.exists_max_image V₀ (fun v => (starAt F v).card) hV₀
  refine ⟨x, hxV₀, le_antisymm ?_ ?_⟩
  · exact Finset.le_sup (f := fun v => (starAt F v).card) hxV₀
  · exact Finset.sup_le fun v hv => hmax v hv

/-! ## Centered self-dual upset properties (for Lemma 3.1 and Proposition 4.3) -/

lemma centeredUpset_isUpset {V : Type u} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} (hB : IsIntersecting B) (x : V) :
    IsUpset (centeredUpset B x) := by
  intro A A' hA hAA'
  simp only [centeredUpset, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
  by_cases hxA : x ∈ A
  · have hxA' : x ∈ A' := hAA' hxA
    simp only [hxA, ite_true] at hA
    simp only [hxA', ite_true]
    intro W hW
    exact (hA W hW).mono (Finset.inter_subset_inter_right hAA')
  · simp only [hxA, ite_false] at hA
    obtain ⟨W₀, hW₀B, hW₀A⟩ := hA
    by_cases hxA' : x ∈ A'
    · simp only [hxA', ite_true]
      intro W hW
      exact (hB W₀ hW₀B W hW).mono
        (Finset.inter_subset_inter_right (Finset.Subset.trans hW₀A hAA'))
    · simp only [hxA', ite_false]
      exact ⟨W₀, hW₀B, Finset.Subset.trans hW₀A hAA'⟩

lemma centeredUpset_isSelfDual {V : Type u} [Fintype V] [DecidableEq V]
    (B : Finset (Finset V)) (x : V) :
    IsSelfDual (centeredUpset B x) := by
  intro A
  simp only [centeredUpset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
  by_cases hxA : x ∈ A
  · simp only [hxA, ite_true, not_true_eq_false, ite_false]
    constructor
    · intro h ⟨W, hWB, hWsub⟩
      obtain ⟨y, hy⟩ := h W hWB
      have hyA : y ∈ A := (Finset.mem_inter.mp hy).1
      have hyW : y ∈ W := (Finset.mem_inter.mp hy).2
      exact (Finset.mem_compl.mp (hWsub hyW)) hyA
    · intro h W hWB
      by_contra hne
      apply h
      refine ⟨W, hWB, fun y hyW => Finset.mem_compl.mpr fun hyA => ?_⟩
      exact hne ⟨y, Finset.mem_inter.mpr ⟨hyA, hyW⟩⟩
  · simp only [hxA, ite_false, not_false_eq_true, ite_true]
    constructor
    · rintro ⟨W, hWB, hWA⟩ h
      obtain ⟨y, hy⟩ := h W hWB
      have hyAc : y ∈ Aᶜ := (Finset.mem_inter.mp hy).1
      have hyW : y ∈ W := (Finset.mem_inter.mp hy).2
      exact (Finset.mem_compl.mp hyAc) (hWA hyW)
    · intro h
      push Not at h
      obtain ⟨W, hWB, hdisj⟩ := h
      refine ⟨W, hWB, fun y hyW => ?_⟩
      by_contra hyA
      have : y ∈ Aᶜ ∩ W := Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hyA, hyW⟩
      rw [hdisj] at this
      exact Finset.notMem_empty y this

lemma subset_centeredUpset {V : Type u} [Fintype V] [DecidableEq V]
    {I : Finset (Finset V)} (hI : IsIntersecting I) (x : V) :
    I ⊆ centeredUpset (I \ starAt I x) x := by
  intro A hAI
  simp only [centeredUpset, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hxA : x ∈ A
  · simp only [hxA, ite_true]
    intro W hW
    exact hI A hAI W (Finset.mem_sdiff.mp hW).1
  · simp only [hxA, ite_false]
    refine ⟨A, Finset.mem_sdiff.mpr ⟨hAI, ?_⟩, Finset.Subset.refl A⟩
    simp [starAt, hxA]

/-! ## Rank counts `P_j`, `M_j` and extension balance -/

/-- Admitted off-star faces at rank `j`:
`P_j(D, B, x) = |{A ∈ D^j : x ∉ A ∧ ∃ W ∈ B, W ⊆ A}|`. -/
def admittedOffStar {V : Type u} [DecidableEq V]
    (D B : Finset (Finset V)) (x : V) (j : ℕ) : Finset (Finset V) :=
  (level D j).filter (fun A => x ∉ A ∧ ∃ W ∈ B, W ⊆ A)

/-- Unadmitted star faces at rank `j`:
`M_j(D, B, x) = |{A ∈ D^j : x ∈ A ∧ ∃ W ∈ B, Disjoint A W}|`. -/
def missedOnStar {V : Type u} [DecidableEq V]
    (D B : Finset (Finset V)) (x : V) (j : ℕ) : Finset (Finset V) :=
  (level D j).filter (fun A => x ∈ A ∧ ∃ W ∈ B, Disjoint A W)

/-- **Balance inequality Eq. (3.2)** for the auxiliary downset `L = auxDownset D I r`:
`∑_{j=1}^{r+1} P_j ≤ ∑_{j=1}^r M_j`. -/
theorem balance_ineq {V : Type u} [DecidableEq V]
    {D I : Finset (Finset V)} {r : ℕ}
    (hD : IsHereditary D) (hIsub : I ⊆ truncation D r) (hI : IsIntersecting I)
    {x : V} (hx : x ∈ support D)
    (hxmax : (starAt (auxDownset D I r) x).card = maxStarSize (support D) (auxDownset D I r)) :
    let B := I \ starAt I x
    ∑ j ∈ Finset.Icc 1 (r + 1), (admittedOffStar D B x j).card ≤
      ∑ j ∈ Finset.Icc 1 r, (missedOnStar D B x j).card := by
  intro B
  let L := auxDownset D I r
  have hLher : IsHereditary L := auxDownset_isHereditary hD r
  have hLsubD : L ⊆ D := auxDownset_subset D I r
  let W := {v : V // v ∈ support D}
  have : Nonempty W := ⟨⟨x, hx⟩⟩
  let xW : W := ⟨x, hx⟩
  let liftSet : Finset W → Finset V := fun S => S.image Subtype.val
  let dropSet : Finset V → Finset W := fun A => Finset.univ.filter (fun v : W => v.1 ∈ A)
  have hlift_drop : ∀ A ∈ D, liftSet (dropSet A) = A := by
    intro A hAD
    ext y
    simp only [liftSet, dropSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨z, _⟩, hzA, rfl⟩; exact hzA
    · intro hyA
      exact ⟨⟨y, Finset.mem_biUnion.mpr ⟨A, hAD, hyA⟩⟩, hyA, rfl⟩
  have hdrop_inj : Set.InjOn dropSet (D : Set (Finset V)) := by
    intro A hA B' hB' heq
    rw [← hlift_drop A hA, ← hlift_drop B' hB', heq]
  have hdrop_sub : ∀ A ∈ D, ∀ C ∈ D, dropSet A ⊆ dropSet C ↔ A ⊆ C := by
    intro A hA C hC
    constructor
    · intro h y hyA
      have hyS : y ∈ support D := Finset.mem_biUnion.mpr ⟨A, hA, hyA⟩
      have := h (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨y, hyS⟩, hyA⟩)
      exact (Finset.mem_filter.mp this).2
    · intro h v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, h (Finset.mem_filter.mp hv).2⟩
  have hdrop_disj : ∀ A ∈ D, ∀ C ∈ D, Disjoint (dropSet A) (dropSet C) ↔ Disjoint A C := by
    intro A hA C hC
    rw [Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · intro h y hyA hyC
      have hyS : y ∈ support D := Finset.mem_biUnion.mpr ⟨A, hA, hyA⟩
      have h1 : (⟨y, hyS⟩ : W) ∈ dropSet A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyA⟩
      have h2 : (⟨y, hyS⟩ : W) ∈ dropSet C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyC⟩
      exact h h1 h2
    · intro h v hvA hvC
      exact h (Finset.mem_filter.mp hvA).2 (Finset.mem_filter.mp hvC).2
  let L' : Finset (Finset W) := L.image dropSet
  let B' : Finset (Finset W) := B.image dropSet
  have hBD : B ⊆ D := by
    intro A hAB
    exact (Finset.mem_filter.mp (hIsub (Finset.mem_sdiff.mp hAB).1)).1
  have hL'her : IsHereditary L' := by
    intro A' C' hC' hAC
    obtain ⟨C, hCL, rfl⟩ := Finset.mem_image.mp hC'
    have hsub : liftSet A' ⊆ C := by
      intro y hy
      obtain ⟨z, hzA', rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp (hAC hzA')).2
    have hAL : liftSet A' ∈ L := hLher hCL hsub
    refine Finset.mem_image.mpr ⟨liftSet A', hAL, ?_⟩
    ext z
    simp only [dropSet, liftSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨w, hw, hwz⟩
      have : w = z := Subtype.ext hwz
      rwa [← this]
    · intro hz; exact ⟨z, hz, rfl⟩
  have hB'int : IsIntersecting B' := by
    intro A' hA' C' hC'
    obtain ⟨A, hAB, rfl⟩ := Finset.mem_image.mp hA'
    obtain ⟨C, hCB, rfl⟩ := Finset.mem_image.mp hC'
    obtain ⟨y, hy⟩ := hI A (Finset.mem_sdiff.mp hAB).1 C (Finset.mem_sdiff.mp hCB).1
    have hyA : y ∈ A := (Finset.mem_inter.mp hy).1
    have hyC : y ∈ C := (Finset.mem_inter.mp hy).2
    have hyS : y ∈ support D := Finset.mem_biUnion.mpr ⟨A, hBD hAB, hyA⟩
    exact ⟨⟨y, hyS⟩, Finset.mem_inter.mpr ⟨by simp [dropSet, hyA], by simp [dropSet, hyC]⟩⟩
  let U := centeredUpset B' xW
  have hUup : IsUpset U := centeredUpset_isUpset hB'int xW
  have hUSD : IsSelfDual U := centeredUpset_isSelfDual B' xW
  have h1 := trace_lower_bound U L' hUup hUSD hL'her
  have h2 := trace_upper_bound U L' hUSD
  have hULle : (U ∩ L').card ≤ maxStarSize Finset.univ L' := by
    have hr : ((U ∩ L').card : ℝ) ≤ (maxStarSize Finset.univ L' : ℝ) := le_trans h1 h2
    exact_mod_cast hr
  have hstar_eq : ∀ w : W, (starAt L' w).card = (starAt L w.1).card := by
    intro w
    have hset : starAt L' w = (starAt L w.1).image dropSet := by
      ext A'
      simp only [starAt, L', Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨A, hAL, rfl⟩, hwA⟩
        exact ⟨A, ⟨hAL, (Finset.mem_filter.mp hwA).2⟩, rfl⟩
      · rintro ⟨A, ⟨hAL, hwA⟩, rfl⟩
        exact ⟨⟨A, hAL, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwA⟩⟩
    rw [hset]
    exact Finset.card_image_of_injOn
      (hdrop_inj.mono (Finset.coe_subset.mpr (Finset.Subset.trans (Finset.filter_subset _ _) hLsubD)))
  have hmax_le : maxStarSize Finset.univ L' ≤ (starAt L' xW).card := by
    rw [hstar_eq xW, hxmax]
    unfold maxStarSize
    refine Finset.sup_le fun w _ => ?_
    rw [hstar_eq w]
    exact Finset.le_sup (f := fun v => (starAt L v).card) w.2
  have hULleLx : (U ∩ L').card ≤ (starAt L' xW).card := le_trans hULle hmax_le
  -- Split `U ∩ L'` and `starAt L' xW` along their common intersection
  have hdiff_le : ((U ∩ L') \ starAt L' xW).card ≤ (starAt L' xW \ U).card := by
    have hA : (U ∩ L').card = ((U ∩ L') \ starAt L' xW).card + ((U ∩ L') ∩ starAt L' xW).card :=
      (Finset.card_sdiff_add_card_inter (U ∩ L') (starAt L' xW)).symm
    have hB : (starAt L' xW).card = (starAt L' xW \ U).card + (starAt L' xW ∩ U).card :=
      (Finset.card_sdiff_add_card_inter (starAt L' xW) U).symm
    have hinter_eq : (U ∩ L') ∩ starAt L' xW = starAt L' xW ∩ U := by
      ext A
      simp only [Finset.mem_inter, starAt, Finset.mem_filter]
      tauto
    have hinter_card : ((U ∩ L') ∩ starAt L' xW).card = (starAt L' xW ∩ U).card :=
      congrArg Finset.card hinter_eq
    omega
  -- Identify `(U ∩ L') \ starAt L' xW` with `biUnion (Icc 1 (r+1)) (admittedOffStar D B x)`
  let Pset := (Finset.Icc 1 (r + 1)).biUnion (admittedOffStar D B x)
  let Mset := (Finset.Icc 1 r).biUnion (missedOnStar D B x)
  have hP_card : Pset.card = ∑ j ∈ Finset.Icc 1 (r + 1), (admittedOffStar D B x j).card := by
    refine Finset.card_biUnion fun i _ j _ hij => ?_
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro A hi hj
    have h1 : A.card = i := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have h2 : A.card = j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    exact hij (h1.symm.trans h2)
  have hM_card : Mset.card = ∑ j ∈ Finset.Icc 1 r, (missedOnStar D B x j).card := by
    refine Finset.card_biUnion fun i _ j _ hij => ?_
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro A hi hj
    have h1 : A.card = i := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have h2 : A.card = j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    exact hij (h1.symm.trans h2)
  have hP_img : Pset.image dropSet = (U ∩ L') \ starAt L' xW := by
    ext A'
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_inter, starAt, Finset.mem_filter]
    constructor
    · rintro ⟨A, hAP, rfl⟩
      obtain ⟨j, hj, hAj⟩ := Finset.mem_biUnion.mp hAP
      have hAlvl : A ∈ level D j := (Finset.mem_filter.mp hAj).1
      have hAD : A ∈ D := (Finset.mem_filter.mp hAlvl).1
      have hAcard : A.card = j := (Finset.mem_filter.mp hAlvl).2
      have hxA : x ∉ A := (Finset.mem_filter.mp hAj).2.1
      obtain ⟨W₀, hW₀B, hW₀A⟩ := (Finset.mem_filter.mp hAj).2.2
      have hW₀I : W₀ ∈ I := (Finset.mem_sdiff.mp hW₀B).1
      have hAL : A ∈ L := by
        have hjle : j ≤ r + 1 := (Finset.mem_Icc.mp hj).2
        by_cases hjr : j ≤ r
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hAD, by omega⟩)
        · have hjr1 : j = r + 1 := by omega
          exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hAD, by omega⟩, ⟨W₀, hW₀I, hW₀A⟩⟩)
      have hxA' : xW ∉ dropSet A := by simp [dropSet, xW, hxA]
      refine ⟨⟨?_, Finset.mem_image.mpr ⟨A, hAL, rfl⟩⟩, fun h => hxA' h.2⟩
      simp only [U, centeredUpset, Finset.mem_filter, Finset.mem_univ, true_and, hxA', ite_false]
      exact ⟨dropSet W₀, Finset.mem_image.mpr ⟨W₀, hW₀B, rfl⟩,
        (hdrop_sub W₀ (hBD hW₀B) A hAD).mpr hW₀A⟩
    · rintro ⟨⟨hAU, hAL'⟩, hnotStar⟩
      obtain ⟨A, hAL, rfl⟩ := Finset.mem_image.mp hAL'
      have hAD : A ∈ D := hLsubD hAL
      have hxA' : xW ∉ dropSet A := fun hx' => hnotStar ⟨hAL', hx'⟩
      have hxA : x ∉ A := by
        intro hxA; exact hxA' (Finset.mem_filter.mpr ⟨Finset.mem_univ xW, hxA⟩)
      simp only [U, centeredUpset, Finset.mem_filter, Finset.mem_univ, true_and, hxA',
        ite_false] at hAU
      obtain ⟨W', hW'B', hW'sub⟩ := hAU
      obtain ⟨W₀, hW₀B, rfl⟩ := Finset.mem_image.mp hW'B'
      have hW₀A : W₀ ⊆ A := (hdrop_sub W₀ (hBD hW₀B) A hAD).mp hW'sub
      have hW₀I : W₀ ∈ I := (Finset.mem_sdiff.mp hW₀B).1
      have hW₀ne : W₀.Nonempty := (hI W₀ hW₀I W₀ hW₀I).mono (Finset.inter_subset_left)
      have hApos : 1 ≤ A.card := by
        have := Finset.card_le_card hW₀A
        have := Finset.card_pos.mpr hW₀ne
        omega
      have hAle : A.card ≤ r + 1 := by
        rcases Finset.mem_union.mp hAL with htr | htop
        · have := (Finset.mem_filter.mp htr).2; omega
        · have := (Finset.mem_filter.mp (Finset.mem_filter.mp htop).1).2; omega
      refine ⟨A, Finset.mem_biUnion.mpr ⟨A.card, Finset.mem_Icc.mpr ⟨hApos, hAle⟩, ?_⟩, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hAD, rfl⟩, hxA, ⟨W₀, hW₀B, hW₀A⟩⟩
  have hM_img : Mset.image dropSet = starAt L' xW \ U := by
    ext A'
    simp only [Finset.mem_image, Finset.mem_sdiff, starAt, Finset.mem_filter]
    constructor
    · rintro ⟨A, hAM, rfl⟩
      obtain ⟨j, hj, hAj⟩ := Finset.mem_biUnion.mp hAM
      have hAlvl : A ∈ level D j := (Finset.mem_filter.mp hAj).1
      have hAD : A ∈ D := (Finset.mem_filter.mp hAlvl).1
      have hAcard : A.card = j := (Finset.mem_filter.mp hAlvl).2
      have hxA : x ∈ A := (Finset.mem_filter.mp hAj).2.1
      obtain ⟨W₀, hW₀B, hdisj⟩ := (Finset.mem_filter.mp hAj).2.2
      have hAL : A ∈ L :=
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hAD, by have := (Finset.mem_Icc.mp hj).2; omega⟩)
      have hxA' : xW ∈ dropSet A := Finset.mem_filter.mpr ⟨Finset.mem_univ xW, hxA⟩
      refine ⟨⟨Finset.mem_image.mpr ⟨A, hAL, rfl⟩, hxA'⟩, ?_⟩
      simp only [U, centeredUpset, Finset.mem_filter, Finset.mem_univ, true_and, hxA', ite_true]
      intro hall
      have hne := hall (dropSet W₀) (Finset.mem_image.mpr ⟨W₀, hW₀B, rfl⟩)
      have hdisj' := (hdrop_disj A hAD W₀ (hBD hW₀B)).mpr hdisj
      exact Finset.not_disjoint_iff_nonempty_inter.mpr hne hdisj'
    · rintro ⟨⟨hAL', hxA'⟩, hnotU⟩
      obtain ⟨A, hAL, rfl⟩ := Finset.mem_image.mp hAL'
      have hAD : A ∈ D := hLsubD hAL
      have hxA : x ∈ A := (Finset.mem_filter.mp hxA').2
      simp only [U, centeredUpset, Finset.mem_filter, Finset.mem_univ, true_and, hxA',
        ite_true] at hnotU
      push Not at hnotU
      obtain ⟨W', hW'B', hinter0⟩ := hnotU
      obtain ⟨W₀, hW₀B, rfl⟩ := Finset.mem_image.mp hW'B'
      have hdisj' : Disjoint (dropSet A) (dropSet W₀) :=
        Finset.disjoint_iff_inter_eq_empty.mpr hinter0
      have hdisj : Disjoint A W₀ := (hdrop_disj A hAD W₀ (hBD hW₀B)).mp hdisj'
      have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩
      have hAle : A.card ≤ r := by
        rcases Finset.mem_union.mp hAL with htr | htop
        · exact (Finset.mem_filter.mp htr).2
        · exfalso
          obtain ⟨W₁, hW₁I, hW₁A⟩ := (Finset.mem_filter.mp htop).2
          have hW₀I : W₀ ∈ I := (Finset.mem_sdiff.mp hW₀B).1
          obtain ⟨y, hy⟩ := hI W₁ hW₁I W₀ hW₀I
          have hyA : y ∈ A := hW₁A (Finset.mem_inter.mp hy).1
          have hyW₀ : y ∈ W₀ := (Finset.mem_inter.mp hy).2
          exact Finset.disjoint_left.mp hdisj hyA hyW₀
      refine ⟨A, Finset.mem_biUnion.mpr ⟨A.card, Finset.mem_Icc.mpr ⟨hApos, hAle⟩, ?_⟩, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hAD, rfl⟩, hxA, ⟨W₀, hW₀B, hdisj⟩⟩
  have hPsubD : Pset ⊆ D := by
    intro A hA
    obtain ⟨j, _, hAj⟩ := Finset.mem_biUnion.mp hA
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hAj).1).1
  have hMsubD : Mset ⊆ D := by
    intro A hA
    obtain ⟨j, _, hAj⟩ := Finset.mem_biUnion.mp hA
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hAj).1).1
  have hPeq : Pset.card = ((U ∩ L') \ starAt L' xW).card := by
    rw [← hP_img]
    exact (Finset.card_image_of_injOn (hdrop_inj.mono (Finset.coe_subset.mpr hPsubD))).symm
  have hMeq : Mset.card = (starAt L' xW \ U).card := by
    rw [← hM_img]
    exact (Finset.card_image_of_injOn (hdrop_inj.mono (Finset.coe_subset.mpr hMsubD))).symm
  omega

/-! ## Double-counting extension inequalities Eqs. (3.3)–(3.4) -/

/-- General bipartite double-counting lemma: if every `a ∈ S` has at least `d₁` neighbors
`b ∈ T` (`R a b`), and every `b ∈ T` has at most `d₂` neighbors `a ∈ S`, then
`d₁ * |S| ≤ d₂ * |T|`. -/
lemma double_count {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (R : α → β → Prop) [DecidableRel R]
    (d₁ d₂ : ℕ)
    (h1 : ∀ a ∈ S, d₁ ≤ (T.filter (fun b => R a b)).card)
    (h2 : ∀ b ∈ T, (S.filter (fun a => R a b)).card ≤ d₂) :
    d₁ * S.card ≤ d₂ * T.card := by
  have hsum_eq :
      ∑ a ∈ S, (T.filter (fun b => R a b)).card =
        ∑ b ∈ T, (S.filter (fun a => R a b)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : d₁ * S.card ≤ ∑ a ∈ S, (T.filter (fun b => R a b)).card := by
    calc
      d₁ * S.card = ∑ _a ∈ S, d₁ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ S, (T.filter (fun b => R a b)).card := Finset.sum_le_sum h1
  have hhigh : ∑ b ∈ T, (S.filter (fun a => R a b)).card ≤ d₂ * T.card := by
    calc
      ∑ b ∈ T, (S.filter (fun a => R a b)).card ≤ ∑ _b ∈ T, d₂ := Finset.sum_le_sum h2
      _ = d₂ * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- **Extension inequality Eq. (3.3)**:
`(μ - j - 1) * P_j ≤ (j + 1) * P_{j+1}`. -/
theorem ext_admitted_ineq {V : Type u} [DecidableEq V]
    {D B : Finset (Finset V)} {μ : ℕ}
    (hD : IsHereditary D) (hμ : MinFacetGe D μ) (x : V) (j : ℕ) :
    (μ - j - 1) * (admittedOffStar D B x j).card ≤
      (j + 1) * (admittedOffStar D B x (j + 1)).card := by
  refine double_count (admittedOffStar D B x j) (admittedOffStar D B x (j + 1))
    (fun A A' => A ⊆ A') (μ - j - 1) (j + 1) ?_ ?_
  · intro A hA
    have hAlvl : A ∈ level D j := (Finset.mem_filter.mp hA).1
    have hAD : A ∈ D := (Finset.mem_filter.mp hAlvl).1
    have hAcard : A.card = j := (Finset.mem_filter.mp hAlvl).2
    have hxA : x ∉ A := (Finset.mem_filter.mp hA).2.1
    obtain ⟨W, hWB, hWA⟩ := (Finset.mem_filter.mp hA).2.2
    obtain ⟨F, hF, hAF⟩ := exists_facet_superset hAD
    have hFcard : μ ≤ F.card := hμ F hF
    let avail := (F \ A).erase x
    have havail_card : μ - j - 1 ≤ avail.card := by
      have h1 : (F \ A).card = F.card - A.card := Finset.card_sdiff_of_subset hAF
      have h2 : (F \ A).card - 1 ≤ avail.card := Finset.pred_card_le_card_erase
      omega
    have hsub : avail.image (fun z => insert z A) ⊆
        (admittedOffStar D B x (j + 1)).filter (fun A' => A ⊆ A') := by
      intro A' hA'
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hA'
      have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
      have hzFA : z ∈ F \ A := (Finset.mem_erase.mp hz).2
      have hzF : z ∈ F := (Finset.mem_sdiff.mp hzFA).1
      have hzA : z ∉ A := (Finset.mem_sdiff.mp hzFA).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_, ?_⟩,
        Finset.subset_insert z A⟩
      · exact hD hF.1 (Finset.insert_subset hzF hAF)
      · rw [Finset.card_insert_of_notMem hzA, hAcard]
      · intro hxins
        rcases Finset.mem_insert.mp hxins with rfl | h
        · exact hzx rfl
        · exact hxA h
      · exact ⟨W, hWB, Finset.Subset.trans hWA (Finset.subset_insert z A)⟩
    have hinj : Set.InjOn (fun z => insert z A) (avail : Set V) := by
      intro z₁ hz₁ z₂ hz₂ heq
      dsimp only at heq
      have hz₁A : z₁ ∉ A := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hz₁).2).2
      have hmem : z₁ ∈ insert z₂ A := by
        rw [← heq]
        exact Finset.mem_insert_self z₁ A
      rcases Finset.mem_insert.mp hmem with rfl | h
      · rfl
      · exact False.elim (hz₁A h)
    calc
      μ - j - 1 ≤ avail.card := havail_card
      _ = (avail.image (fun z => insert z A)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((admittedOffStar D B x (j + 1)).filter (fun A' => A ⊆ A')).card :=
          Finset.card_le_card hsub
  · intro A' hA'
    have hA'card : A'.card = j + 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hA').1).2
    have hsub : (admittedOffStar D B x j).filter (fun A => A ⊆ A') ⊆
        A'.image (fun z => A'.erase z) := by
      intro A hA
      have hA1 : A ∈ admittedOffStar D B x j := (Finset.mem_filter.mp hA).1
      have hAA' : A ⊆ A' := (Finset.mem_filter.mp hA).2
      have hAcard : A.card = j := (Finset.mem_filter.mp (Finset.mem_filter.mp hA1).1).2
      have hsdiff : (A' \ A).card = 1 := by
        rw [Finset.card_sdiff_of_subset hAA', hA'card, hAcard]; omega
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hsdiff
      have hzA' : z ∈ A' := (Finset.mem_sdiff.mp (hz ▸ Finset.mem_singleton_self z)).1
      refine Finset.mem_image.mpr ⟨z, hzA', ?_⟩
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
        intro hyz
        subst hyz
        have : y ∉ A := (Finset.mem_sdiff.mp (hz ▸ Finset.mem_singleton_self y)).2
        exact this hyA
    calc
      ((admittedOffStar D B x j).filter (fun A => A ⊆ A')).card
        ≤ (A'.image (fun z => A'.erase z)).card := Finset.card_le_card hsub
      _ ≤ A'.card := Finset.card_image_le
      _ = j + 1 := hA'card

/-- **Witnessed omission inequality Eq. (3.4)**:
`(μ - r - j) * M_j ≤ j * M_{j+1}` whenever every `W ∈ B` has `|W| ≤ r`. -/
theorem ext_missed_ineq {V : Type u} [DecidableEq V]
    {D B : Finset (Finset V)} {μ r : ℕ}
    (hD : IsHereditary D) (hμ : MinFacetGe D μ)
    (hBcard : ∀ W ∈ B, W.card ≤ r) (x : V) (j : ℕ) :
    (μ - r - j) * (missedOnStar D B x j).card ≤
      j * (missedOnStar D B x (j + 1)).card := by
  refine double_count (missedOnStar D B x j) (missedOnStar D B x (j + 1))
    (fun A A' => A ⊆ A') (μ - r - j) j ?_ ?_
  · intro A hA
    have hAlvl : A ∈ level D j := (Finset.mem_filter.mp hA).1
    have hAD : A ∈ D := (Finset.mem_filter.mp hAlvl).1
    have hAcard : A.card = j := (Finset.mem_filter.mp hAlvl).2
    have hxA : x ∈ A := (Finset.mem_filter.mp hA).2.1
    obtain ⟨W, hWB, hdisj⟩ := (Finset.mem_filter.mp hA).2.2
    obtain ⟨F, hF, hAF⟩ := exists_facet_superset hAD
    have hFcard : μ ≤ F.card := hμ F hF
    let avail := F \ (A ∪ W)
    have havail_card : μ - r - j ≤ avail.card := by
      dsimp only [avail]
      have h1 : F.card - (A ∪ W).card ≤ (F \ (A ∪ W)).card := Finset.le_card_sdiff _ _
      have h2 : (A ∪ W).card ≤ A.card + W.card := Finset.card_union_le A W
      have h3 : W.card ≤ r := hBcard W hWB
      omega
    have hsub : avail.image (fun z => insert z A) ⊆
        (missedOnStar D B x (j + 1)).filter (fun A' => A ⊆ A') := by
      intro A' hA'
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hA'
      have hzF : z ∈ F := (Finset.mem_sdiff.mp hz).1
      have hzAW : z ∉ A ∪ W := (Finset.mem_sdiff.mp hz).2
      have hzA : z ∉ A := fun h => hzAW (Finset.mem_union_left W h)
      have hzW : z ∉ W := fun h => hzAW (Finset.mem_union_right A h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_, ?_⟩,
        Finset.subset_insert z A⟩
      · exact hD hF.1 (Finset.insert_subset hzF hAF)
      · rw [Finset.card_insert_of_notMem hzA, hAcard]
      · exact Finset.mem_insert_of_mem hxA
      · refine ⟨W, hWB, Finset.disjoint_insert_left.mpr ⟨hzW, hdisj⟩⟩
    have hinj : Set.InjOn (fun z => insert z A) (avail : Set V) := by
      intro z₁ hz₁ z₂ hz₂ heq
      dsimp only at heq
      have hz₁A : z₁ ∉ A := fun h => (Finset.mem_sdiff.mp hz₁).2 (Finset.mem_union_left W h)
      have hmem : z₁ ∈ insert z₂ A := by
        rw [← heq]
        exact Finset.mem_insert_self z₁ A
      rcases Finset.mem_insert.mp hmem with rfl | h
      · rfl
      · exact False.elim (hz₁A h)
    calc
      μ - r - j ≤ avail.card := havail_card
      _ = (avail.image (fun z => insert z A)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((missedOnStar D B x (j + 1)).filter (fun A' => A ⊆ A')).card :=
          Finset.card_le_card hsub
  · intro A' hA'
    have hA'card : A'.card = j + 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hA').1).2
    have hxA' : x ∈ A' := (Finset.mem_filter.mp hA').2.1
    have hsub : (missedOnStar D B x j).filter (fun A => A ⊆ A') ⊆
        (A'.erase x).image (fun z => A'.erase z) := by
      intro A hA
      have hA1 : A ∈ missedOnStar D B x j := (Finset.mem_filter.mp hA).1
      have hAA' : A ⊆ A' := (Finset.mem_filter.mp hA).2
      have hAcard : A.card = j := (Finset.mem_filter.mp (Finset.mem_filter.mp hA1).1).2
      have hxA : x ∈ A := (Finset.mem_filter.mp hA1).2.1
      have hsdiff : (A' \ A).card = 1 := by
        rw [Finset.card_sdiff_of_subset hAA', hA'card, hAcard]; omega
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hsdiff
      have hzmem : z ∈ A' \ A := hz ▸ Finset.mem_singleton_self z
      have hzA' : z ∈ A' := (Finset.mem_sdiff.mp hzmem).1
      have hzA : z ∉ A := (Finset.mem_sdiff.mp hzmem).2
      have hzx : z ≠ x := by rintro rfl; exact hzA hxA
      refine Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzx, hzA'⟩, ?_⟩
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
        rintro rfl
        exact hzA hyA
    calc
      ((missedOnStar D B x j).filter (fun A => A ⊆ A')).card
        ≤ ((A'.erase x).image (fun z => A'.erase z)).card := Finset.card_le_card hsub
      _ ≤ (A'.erase x).card := Finset.card_image_le
      _ = j := by rw [Finset.card_erase_of_mem hxA', hA'card]; omega

/-! ## Telescoping ratio and binomial bounds -/

lemma P_ratio_telescope {V : Type u} [DecidableEq V]
    {D B : Finset (Finset V)} {μ r : ℕ}
    (hD : IsHereditary D) (hμ : MinFacetGe D μ) (h2r : 2 * r ≤ μ) (hr : 1 ≤ r) (x : V) :
    ∀ j : ℕ, 1 ≤ j → j ≤ r →
      ((admittedOffStar D B x j).card : ℝ) ≤
        (p0 μ r) ^ (r - j) * ((admittedOffStar D B x r).card : ℝ) := by
  -- Backward induction on `d = r - j`
  suffices h : ∀ d : ℕ, d < r →
      ((admittedOffStar D B x (r - d)).card : ℝ) ≤
        (p0 μ r) ^ d * ((admittedOffStar D B x r).card : ℝ) by
    intro j hj1 hjr
    have hd : r - j < r := by omega
    have := h (r - j) hd
    have heq : r - (r - j) = j := by omega
    rwa [heq] at this
  intro d
  induction d with
  | zero =>
    intro _
    simp
  | succ d ih =>
    intro hd
    have hjd : r - (d + 1) + 1 = r - d := by omega
    have hstep := ext_admitted_ineq (B := B) hD hμ x (r - (d + 1))
    rw [hjd] at hstep
    have hstepR : ((μ - (r - (d + 1)) - 1 : ℕ) : ℝ) * ((admittedOffStar D B x (r - (d + 1))).card : ℝ) ≤
        ((r - d : ℕ) : ℝ) * ((admittedOffStar D B x (r - d)).card : ℝ) := by
      exact_mod_cast hstep
    have hcast1 : ((μ - (r - (d + 1)) - 1 : ℕ) : ℝ) = (μ : ℝ) - ((r - d : ℕ) : ℝ) := by
      have hle : r - d ≤ μ := by omega
      have h1 : μ - (r - (d + 1)) - 1 = μ - (r - d) := by omega
      rw [h1, Nat.cast_sub hle]
    rw [hcast1] at hstepR
    have hden1 : 0 < (μ : ℝ) - ((r - d : ℕ) : ℝ) := by
      have : r - d < μ := by omega
      have : ((r - d : ℕ) : ℝ) < (μ : ℝ) := Nat.cast_lt.mpr this
      linarith
    have hden2 : 0 < (μ : ℝ) - (r : ℝ) := by
      have : r < μ := by omega
      have : (r : ℝ) < (μ : ℝ) := Nat.cast_lt.mpr this
      linarith
    have hratio : ((r - d : ℕ) : ℝ) / ((μ : ℝ) - ((r - d : ℕ) : ℝ)) ≤ p0 μ r := by
      unfold p0
      rw [div_le_div_iff₀ hden1 hden2]
      have hle : ((r - d : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (Nat.sub_le r d)
      have hμnonneg : (0 : ℝ) ≤ (μ : ℝ) := Nat.cast_nonneg μ
      nlinarith
    have h1step : ((admittedOffStar D B x (r - (d + 1))).card : ℝ) ≤
        p0 μ r * ((admittedOffStar D B x (r - d)).card : ℝ) := by
      have hdiv : ((admittedOffStar D B x (r - (d + 1))).card : ℝ) ≤
          ((r - d : ℕ) : ℝ) / ((μ : ℝ) - ((r - d : ℕ) : ℝ)) *
            ((admittedOffStar D B x (r - d)).card : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hden1]
        linarith
      exact le_trans hdiv (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _))
    have hp0 : 0 ≤ p0 μ r := by
      unfold p0
      exact div_nonneg (Nat.cast_nonneg r) (le_of_lt hden2)
    have hih := ih (by omega)
    calc
      ((admittedOffStar D B x (r - (d + 1))).card : ℝ)
        ≤ p0 μ r * ((admittedOffStar D B x (r - d)).card : ℝ) := h1step
      _ ≤ p0 μ r * ((p0 μ r) ^ d * ((admittedOffStar D B x r).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hih hp0
      _ = (p0 μ r) ^ (d + 1) * ((admittedOffStar D B x r).card : ℝ) := by rw [pow_succ']; ring

lemma M_ratio_telescope {V : Type u} [DecidableEq V]
    {D B : Finset (Finset V)} {μ r : ℕ}
    (hD : IsHereditary D) (hμ : MinFacetGe D μ) (hBcard : ∀ W ∈ B, W.card ≤ r)
    (h2r : 2 * r ≤ μ) (hr : 2 ≤ r) (x : V) :
    ∀ j : ℕ, 1 ≤ j → j ≤ r →
      ((missedOnStar D B x j).card : ℝ) ≤
        (uParam μ r) ^ (r - j) * ((missedOnStar D B x r).card : ℝ) := by
  suffices h : ∀ d : ℕ, d < r →
      ((missedOnStar D B x (r - d)).card : ℝ) ≤
        (uParam μ r) ^ d * ((missedOnStar D B x r).card : ℝ) by
    intro j hj1 hjr
    have hd : r - j < r := by omega
    have := h (r - j) hd
    have heq : r - (r - j) = j := by omega
    rwa [heq] at this
  intro d
  induction d with
  | zero =>
    intro _
    simp
  | succ d ih =>
    intro hd
    have hjd : r - (d + 1) + 1 = r - d := by omega
    have hstep := ext_missed_ineq hD hμ hBcard x (r - (d + 1))
    rw [hjd] at hstep
    let j := r - (d + 1)
    have hstepR : ((μ - r - j : ℕ) : ℝ) * ((missedOnStar D B x j).card : ℝ) ≤
        (j : ℝ) * ((missedOnStar D B x (r - d)).card : ℝ) := by
      exact_mod_cast hstep
    have hcast1 : ((μ - r - j : ℕ) : ℝ) = (μ : ℝ) - (r : ℝ) - (j : ℝ) := by
      have h1 : r ≤ μ := by omega
      have h2 : j ≤ μ - r := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1]
    rw [hcast1] at hstepR
    have hden1 : 0 < (μ : ℝ) - (r : ℝ) - (j : ℝ) := by
      have : r + j < μ := by omega
      have : (r : ℝ) + (j : ℝ) < (μ : ℝ) := by exact_mod_cast this
      linarith
    have hden2 : 0 < (μ : ℝ) - 2 * (r : ℝ) + 1 := by
      have : 2 * r ≤ μ := h2r
      have : 2 * (r : ℝ) ≤ (μ : ℝ) := by exact_mod_cast this
      linarith
    have hratio : (j : ℝ) / ((μ : ℝ) - (r : ℝ) - (j : ℝ)) ≤ uParam μ r := by
      unfold uParam
      rw [div_le_div_iff₀ hden1 hden2]
      have hjle : (j : ℝ) ≤ (r : ℝ) - 1 := by
        have : j + 1 ≤ r := by omega
        have : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast this
        linarith
      have hμr : (0 : ℝ) ≤ (μ : ℝ) - (r : ℝ) := by
        have : r ≤ μ := by omega
        have : (r : ℝ) ≤ (μ : ℝ) := Nat.cast_le.mpr this
        linarith
      nlinarith
    have h1step : ((missedOnStar D B x j).card : ℝ) ≤
        uParam μ r * ((missedOnStar D B x (r - d)).card : ℝ) := by
      have hdiv : ((missedOnStar D B x j).card : ℝ) ≤
          (j : ℝ) / ((μ : ℝ) - (r : ℝ) - (j : ℝ)) *
            ((missedOnStar D B x (r - d)).card : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hden1]
        linarith
      exact le_trans hdiv (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _))
    have hu : 0 ≤ uParam μ r := by
      unfold uParam
      have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
        linarith
      exact div_nonneg hr1 (le_of_lt hden2)
    have hih := ih (by omega)
    calc
      ((missedOnStar D B x j).card : ℝ)
        ≤ uParam μ r * ((missedOnStar D B x (r - d)).card : ℝ) := h1step
      _ ≤ uParam μ r * ((uParam μ r) ^ d * ((missedOnStar D B x r).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hih hu
      _ = (uParam μ r) ^ (d + 1) * ((missedOnStar D B x r).card : ℝ) := by rw [pow_succ']; ring

/-- Binomial telescope for `P_j` (needs only `r + 1 ≤ μ`!). -/
lemma P_binom_telescope {V : Type u} [DecidableEq V]
    {D B : Finset (Finset V)} {μ r : ℕ}
    (hD : IsHereditary D) (hμ : MinFacetGe D μ) (hμr : r + 1 ≤ μ) (x : V) :
    ∀ j : ℕ, j ≤ r →
      ((admittedOffStar D B x j).card : ℝ) ≤
        ((Nat.choose (μ - 1) j : ℝ) / (Nat.choose (μ - 1) r : ℝ)) *
          ((admittedOffStar D B x r).card : ℝ) := by
  have hcr_pos : (0 : ℝ) < (Nat.choose (μ - 1) r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  -- Prove `P_j * C(μ - 1, r) ≤ C(μ - 1, j) * P_r` by backward induction
  suffices h : ∀ d : ℕ, d ≤ r →
      (admittedOffStar D B x (r - d)).card * Nat.choose (μ - 1) r ≤
        Nat.choose (μ - 1) (r - d) * (admittedOffStar D B x r).card by
    intro j hj
    have hd : r - j ≤ r := Nat.sub_le r j
    have hnat := h (r - j) hd
    have heq : r - (r - j) = j := by omega
    rw [heq] at hnat
    have hR : ((admittedOffStar D B x j).card : ℝ) * (Nat.choose (μ - 1) r : ℝ) ≤
        (Nat.choose (μ - 1) j : ℝ) * ((admittedOffStar D B x r).card : ℝ) := by
      exact_mod_cast hnat
    rw [div_mul_eq_mul_div, le_div_iff₀ hcr_pos]
    exact hR
  intro d
  induction d with
  | zero =>
    intro _; simp [mul_comm]
  | succ d ih =>
    intro hd
    have hjd : r - (d + 1) + 1 = r - d := by omega
    let j := r - (d + 1)
    have hstep := ext_admitted_ineq (B := B) hD hμ x j
    rw [show j + 1 = r - d from hjd] at hstep
    -- Absorption identity: `(j + 1) * C(μ - 1, j + 1) = (μ - 1 - j) * C(μ - 1, j)`
    have habs : (j + 1) * Nat.choose (μ - 1) (j + 1) = (μ - 1 - j) * Nat.choose (μ - 1) j := by
      have h1 := Nat.choose_succ_right_eq (μ - 1) j
      -- `C(n, k+1) * (k+1) = C(n, k) * (n - k)`
      linarith
    have hsub_eq : μ - j - 1 = μ - 1 - j := by omega
    rw [hsub_eq] at hstep
    have hpos : 0 < μ - 1 - j := by omega
    have hih := ih (by omega)
    -- Multiply `hstep` by `C(μ - 1, r)` and use `hih` and `habs`
    have hmul :
        (μ - 1 - j) * ((admittedOffStar D B x j).card * Nat.choose (μ - 1) r) ≤
          (μ - 1 - j) * (Nat.choose (μ - 1) j * (admittedOffStar D B x r).card) := by
      calc
        (μ - 1 - j) * ((admittedOffStar D B x j).card * Nat.choose (μ - 1) r)
          = ((μ - 1 - j) * (admittedOffStar D B x j).card) * Nat.choose (μ - 1) r := by ring
        _ ≤ ((r - d) * (admittedOffStar D B x (r - d)).card) * Nat.choose (μ - 1) r :=
            Nat.mul_le_mul_right _ (by simpa [hjd] using hstep)
        _ = (r - d) * ((admittedOffStar D B x (r - d)).card * Nat.choose (μ - 1) r) := by ring
        _ ≤ (r - d) * (Nat.choose (μ - 1) (r - d) * (admittedOffStar D B x r).card) :=
            Nat.mul_le_mul_left _ hih
        _ = ((j + 1) * Nat.choose (μ - 1) (j + 1)) * (admittedOffStar D B x r).card := by
            rw [hjd]; ring
        _ = (μ - 1 - j) * (Nat.choose (μ - 1) j * (admittedOffStar D B x r).card) := by
            rw [habs]; ring
    exact Nat.le_of_mul_le_mul_left hmul hpos

/-- Binomial telescope for `M_j` (`2 * r ≤ μ`, `1 ≤ j ≤ r`). -/
lemma M_binom_telescope {V : Type u} [DecidableEq V]
    {D B : Finset (Finset V)} {μ r : ℕ}
    (hD : IsHereditary D) (hμ : MinFacetGe D μ) (hBcard : ∀ W ∈ B, W.card ≤ r)
    (h2r : 2 * r ≤ μ) (hr : 1 ≤ r) (x : V) :
    ∀ j : ℕ, 1 ≤ j → j ≤ r →
      ((missedOnStar D B x j).card : ℝ) ≤
        ((Nat.choose (μ - r - 1) (j - 1) : ℝ) / (Nat.choose (μ - r - 1) (r - 1) : ℝ)) *
          ((missedOnStar D B x r).card : ℝ) := by
  have hcr_pos : (0 : ℝ) < (Nat.choose (μ - r - 1) (r - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  suffices h : ∀ d : ℕ, d < r →
      (missedOnStar D B x (r - d)).card * Nat.choose (μ - r - 1) (r - 1) ≤
        Nat.choose (μ - r - 1) (r - d - 1) * (missedOnStar D B x r).card by
    intro j hj1 hjr
    have hd : r - j < r := by omega
    have hnat := h (r - j) hd
    have heq : r - (r - j) = j := by omega
    rw [heq] at hnat
    have hR : ((missedOnStar D B x j).card : ℝ) * (Nat.choose (μ - r - 1) (r - 1) : ℝ) ≤
        (Nat.choose (μ - r - 1) (j - 1) : ℝ) * ((missedOnStar D B x r).card : ℝ) := by
      exact_mod_cast hnat
    rw [div_mul_eq_mul_div, le_div_iff₀ hcr_pos]
    exact hR
  intro d
  induction d with
  | zero =>
    intro _; simp [mul_comm]
  | succ d ih =>
    intro hd
    let j := r - (d + 1)
    have hjd : j + 1 = r - d := by omega
    have hj1 : 1 ≤ j := by omega
    have hstep := ext_missed_ineq hD hμ hBcard x j
    rw [hjd] at hstep
    have habs : j * Nat.choose (μ - r - 1) j = (μ - r - j) * Nat.choose (μ - r - 1) (j - 1) := by
      have h1 := Nat.choose_succ_right_eq (μ - r - 1) (j - 1)
      have h2 : j - 1 + 1 = j := by omega
      have h3 : μ - r - 1 - (j - 1) = μ - r - j := by omega
      rw [h2, h3] at h1
      linarith
    have hpos : 0 < μ - r - j := by omega
    have hih := ih (by omega)
    have hmul :
        (μ - r - j) * ((missedOnStar D B x j).card * Nat.choose (μ - r - 1) (r - 1)) ≤
          (μ - r - j) * (Nat.choose (μ - r - 1) (j - 1) * (missedOnStar D B x r).card) := by
      calc
        (μ - r - j) * ((missedOnStar D B x j).card * Nat.choose (μ - r - 1) (r - 1))
          = ((μ - r - j) * (missedOnStar D B x j).card) * Nat.choose (μ - r - 1) (r - 1) := by ring
        _ ≤ (j * (missedOnStar D B x (r - d)).card) * Nat.choose (μ - r - 1) (r - 1) :=
            Nat.mul_le_mul_right _ hstep
        _ = j * ((missedOnStar D B x (r - d)).card * Nat.choose (μ - r - 1) (r - 1)) := by ring
        _ ≤ j * (Nat.choose (μ - r - 1) (r - d - 1) * (missedOnStar D B x r).card) :=
            Nat.mul_le_mul_left _ hih
        _ = (j * Nat.choose (μ - r - 1) j) * (missedOnStar D B x r).card := by
            have : r - d - 1 = j := by omega
            rw [this]; ring
        _ = (μ - r - j) * (Nat.choose (μ - r - 1) (j - 1) * (missedOnStar D B x r).card) := by
            rw [habs]; ring
    exact Nat.le_of_mul_le_mul_left hmul hpos

/-! ## Proof of Lemma 3.1 (and exposed `M_J` bound for Corollary 3.4) -/

lemma card_B_le_sum_P {V : Type u} [DecidableEq V]
    {D I : Finset (Finset V)} {J : Finset ℕ}
    (hIsub : I ⊆ unionLevels D J) (x : V) :
    (I \ starAt I x).card ≤ ∑ j ∈ J, (admittedOffStar D (I \ starAt I x) x j).card := by
  let B := I \ starAt I x
  have hsub : B ⊆ J.biUnion (admittedOffStar D B x) := by
    intro A hAB
    have hAI : A ∈ I := (Finset.mem_sdiff.mp hAB).1
    have hxA : x ∉ A := by
      intro hxA
      exact (Finset.mem_sdiff.mp hAB).2 (Finset.mem_filter.mpr ⟨hAI, hxA⟩)
    have hAF : A ∈ unionLevels D J := hIsub hAI
    have hAD : A ∈ D := (Finset.mem_filter.mp hAF).1
    have hAcJ : A.card ∈ J := (Finset.mem_filter.mp hAF).2
    exact Finset.mem_biUnion.mpr ⟨A.card, hAcJ,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hAD, rfl⟩, hxA, ⟨A, hAB, Finset.Subset.refl A⟩⟩⟩
  have hdisj_card : (J.biUnion (admittedOffStar D B x)).card =
      ∑ j ∈ J, (admittedOffStar D B x j).card := by
    refine Finset.card_biUnion fun i _ j _ hij => ?_
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro A hi hj
    have h1 : A.card = i := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have h2 : A.card = j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    exact hij (h1.symm.trans h2)
  rw [← hdisj_card]
  exact Finset.card_le_card hsub

lemma sum_M_le_star_sdiff {V : Type u} [DecidableEq V]
    {D I : Finset (Finset V)} {J : Finset ℕ}
    (hIsub : I ⊆ unionLevels D J) (hI : IsIntersecting I) (x : V) :
    ∑ j ∈ J, (missedOnStar D (I \ starAt I x) x j).card ≤
      (starAt (unionLevels D J) x).card - (starAt I x).card := by
  let F := unionLevels D J
  let B := I \ starAt I x
  have hdisj_card : (J.biUnion (missedOnStar D B x)).card =
      ∑ j ∈ J, (missedOnStar D B x j).card := by
    refine Finset.card_biUnion fun i _ j _ hij => ?_
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro A hi hj
    have h1 : A.card = i := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have h2 : A.card = j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    exact hij (h1.symm.trans h2)
  have hsub : J.biUnion (missedOnStar D B x) ⊆ starAt F x \ starAt I x := by
    intro A hA
    obtain ⟨j, hjJ, hAj⟩ := Finset.mem_biUnion.mp hA
    have hAlvl : A ∈ level D j := (Finset.mem_filter.mp hAj).1
    have hAD : A ∈ D := (Finset.mem_filter.mp hAlvl).1
    have hAc : A.card = j := (Finset.mem_filter.mp hAlvl).2
    have hxA : x ∈ A := (Finset.mem_filter.mp hAj).2.1
    obtain ⟨W, hWB, hdisj⟩ := (Finset.mem_filter.mp hAj).2.2
    have hWI : W ∈ I := (Finset.mem_sdiff.mp hWB).1
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hAD, hAc ▸ hjJ⟩, hxA⟩, ?_⟩
    intro hAIx
    have hAI : A ∈ I := (Finset.mem_filter.mp hAIx).1
    obtain ⟨y, hy⟩ := hI A hAI W hWI
    exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hy).1 (Finset.mem_inter.mp hy).2
  have hIxsub : starAt I x ⊆ starAt F x := Finset.filter_subset_filter _ hIsub
  rw [← hdisj_card, ← Finset.card_sdiff_of_subset hIxsub]
  exact Finset.card_le_card hsub

/-- Reusable core algebraic step turning `P_j ≤ A_coeff_j * P_r`, `M_j ≤ V_coeff_j * M_r`,
and `P_{r+1} ≥ e * P_r` into `(e/A - V)/(1 + V) * B ≤ |F_x| - |I|`. -/
lemma gate_combine_step {V : Type u} [DecidableEq V]
    {D I : Finset (Finset V)} {J : Finset ℕ} {μ r : ℕ}
    (hD : IsHereditary D) (hμ : MinFacetGe D μ) (hJ : IsRankSet J r) (hμr : r + 1 ≤ μ)
    (hIsub : I ⊆ unionLevels D J) (hI : IsIntersecting I)
    {x : V} (hx : x ∈ support D)
    (hxmax : (starAt (auxDownset D I r) x).card = maxStarSize (support D) (auxDownset D I r))
    {A_val V_val : ℝ} (hA_pos : 0 < A_val) (hV_nonneg : 0 ≤ V_val)
    (hP_bound : ∑ j ∈ J, ((admittedOffStar D (I \ starAt I x) x j).card : ℝ) ≤
      A_val * ((admittedOffStar D (I \ starAt I x) x r).card : ℝ))
    (hM_bound : ∑ j ∈ (Finset.Icc 1 r).filter (fun j => j ∉ J),
        ((missedOnStar D (I \ starAt I x) x j).card : ℝ) ≤
      V_val * ((missedOnStar D (I \ starAt I x) x r).card : ℝ)) :
    let F := unionLevels D J
    let B := I \ starAt I x
    ((starAt F x).card : ℝ) - (I.card : ℝ) ≥
      ((eParam μ r / A_val - V_val) / (1 + V_val)) * (B.card : ℝ) := by
  intro F B
  have hItr : I ⊆ truncation D r := by
    intro A hAI
    have hAF := hIsub hAI
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hAF).1, hJ.2.2.2 _ (Finset.mem_filter.mp hAF).2⟩
  have hbalN := balance_ineq hD hItr hI hx hxmax
  have hbal : (∑ j ∈ Finset.Icc 1 (r + 1), ((admittedOffStar D B x j).card : ℝ)) ≤
      ∑ j ∈ Finset.Icc 1 r, ((missedOnStar D B x j).card : ℝ) := by
    exact_mod_cast hbalN
  have hJsub : J ⊆ Finset.Icc 1 r := by
    intro j hj
    exact Finset.mem_Icc.mpr ⟨hJ.2.1 j hj, hJ.2.2.2 j hj⟩
  -- Left side lower bound: `∑_{1..r+1} P_j ≥ ∑_{j ∈ J} P_j + P_{r+1}`
  have hsplitP : ∑ j ∈ Finset.Icc 1 (r + 1), ((admittedOffStar D B x j).card : ℝ) =
      (∑ j ∈ Finset.Icc 1 r, ((admittedOffStar D B x j).card : ℝ)) +
        ((admittedOffStar D B x (r + 1)).card : ℝ) := by
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : r + 1 ∉ Finset.Icc 1 r := by simp
    rw [hIcc, Finset.sum_insert hnot, add_comm]
  have hPsub : ∑ j ∈ J, ((admittedOffStar D B x j).card : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 r, ((admittedOffStar D B x j).card : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hJsub fun _ _ _ => Nat.cast_nonneg _
  have hB_le_PJ : (B.card : ℝ) ≤ ∑ j ∈ J, ((admittedOffStar D B x j).card : ℝ) := by
    exact_mod_cast card_B_le_sum_P hIsub x
  have hPr1 : eParam μ r * ((admittedOffStar D B x r).card : ℝ) ≤
      ((admittedOffStar D B x (r + 1)).card : ℝ) := by
    have hstep := ext_admitted_ineq (B := B) hD hμ x r
    have hstepR : ((μ - r - 1 : ℕ) : ℝ) * ((admittedOffStar D B x r).card : ℝ) ≤
        ((r + 1 : ℕ) : ℝ) * ((admittedOffStar D B x (r + 1)).card : ℝ) := by
      exact_mod_cast hstep
    have hcast : ((μ - r - 1 : ℕ) : ℝ) = (μ : ℝ) - (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ μ - r), Nat.cast_sub (by omega : r ≤ μ), Nat.cast_one]
    rw [hcast] at hstepR
    have hr1pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    unfold eParam
    rw [div_mul_eq_mul_div, div_le_iff₀ hr1pos]
    push_cast at hstepR
    linarith
  have he_nonneg : 0 ≤ eParam μ r := by
    unfold eParam
    have h1 : (r : ℝ) + 1 ≤ (μ : ℝ) := by exact_mod_cast hμr
    exact div_nonneg (by linarith) (by positivity)
  have hPr_lower : (B.card : ℝ) / A_val ≤ ((admittedOffStar D B x r).card : ℝ) := by
    rw [div_le_iff₀ hA_pos]
    linarith
  have hPr1_lower : (eParam μ r / A_val) * (B.card : ℝ) ≤
      ((admittedOffStar D B x (r + 1)).card : ℝ) := by
    calc
      (eParam μ r / A_val) * (B.card : ℝ) = eParam μ r * ((B.card : ℝ) / A_val) := by ring
      _ ≤ eParam μ r * ((admittedOffStar D B x r).card : ℝ) :=
          mul_le_mul_of_nonneg_left hPr_lower he_nonneg
      _ ≤ ((admittedOffStar D B x (r + 1)).card : ℝ) := hPr1
  have hLHS : (1 + eParam μ r / A_val) * (B.card : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 (r + 1), ((admittedOffStar D B x j).card : ℝ) := by
    rw [hsplitP]
    linarith
  -- Right side upper bound: `∑_{1..r} M_j = M_J + ∑_{j ∉ J} M_j ≤ (1 + V_val) M_J`
  let MJ : ℝ := ∑ j ∈ J, ((missedOnStar D B x j).card : ℝ)
  have hsplitM : ∑ j ∈ Finset.Icc 1 r, ((missedOnStar D B x j).card : ℝ) =
      MJ + ∑ j ∈ (Finset.Icc 1 r).filter (fun j => j ∉ J),
        ((missedOnStar D B x j).card : ℝ) := by
    have hunion : Finset.Icc 1 r = J ∪ (Finset.Icc 1 r).filter (fun j => j ∉ J) := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hj; by_cases hjJ : j ∈ J
        · exact Or.inl hjJ
        · exact Or.inr ⟨hj, hjJ⟩
      · rintro (hjJ | ⟨hj, _⟩)
        · exact hJsub hjJ
        · exact hj
    have hdisj : Disjoint J ((Finset.Icc 1 r).filter (fun j => j ∉ J)) := by
      rw [Finset.disjoint_left]
      intro j hjJ hjf
      exact (Finset.mem_filter.mp hjf).2 hjJ
    conv_lhs => rw [hunion, Finset.sum_union hdisj]
  have hMr_le_MJ : ((missedOnStar D B x r).card : ℝ) ≤ MJ := by
    exact Finset.single_le_sum (f := fun j => ((missedOnStar D B x j).card : ℝ))
      (fun _ _ => Nat.cast_nonneg _) hJ.2.2.1
  have hRHS : ∑ j ∈ Finset.Icc 1 r, ((missedOnStar D B x j).card : ℝ) ≤ (1 + V_val) * MJ := by
    rw [hsplitM]
    have : V_val * ((missedOnStar D B x r).card : ℝ) ≤ V_val * MJ :=
      mul_le_mul_of_nonneg_left hMr_le_MJ hV_nonneg
    linarith
  -- Bound `MJ ≤ |F_x| - |I_x|`
  have hIxsub : starAt I x ⊆ starAt F x := Finset.filter_subset_filter _ hIsub
  have hIxle : (starAt I x).card ≤ (starAt F x).card := Finset.card_le_card hIxsub
  have hMJ_le : MJ ≤ ((starAt F x).card : ℝ) - ((starAt I x).card : ℝ) := by
    have hnat := sum_M_le_star_sdiff hIsub hI x
    have hR : MJ ≤ (((starAt F x).card - (starAt I x).card : ℕ) : ℝ) := by
      dsimp only [MJ, F, B]
      exact_mod_cast hnat
    rwa [Nat.cast_sub hIxle] at hR
  have hIcard : (I.card : ℝ) = ((starAt I x).card : ℝ) + (B.card : ℝ) := by
    have hsub : starAt I x ⊆ I := Finset.filter_subset _ _
    have hnat : (I \ starAt I x).card + (starAt I x).card = I.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    have hR : (B.card : ℝ) + ((starAt I x).card : ℝ) = (I.card : ℝ) := by exact_mod_cast hnat
    linarith
  have h1V_pos : 0 < 1 + V_val := by linarith
  have hcomb : (1 + eParam μ r / A_val) * (B.card : ℝ) ≤
      (1 + V_val) * (((starAt F x).card : ℝ) - ((starAt I x).card : ℝ)) := by
    calc
      (1 + eParam μ r / A_val) * (B.card : ℝ)
        ≤ ∑ j ∈ Finset.Icc 1 (r + 1), ((admittedOffStar D B x j).card : ℝ) := hLHS
      _ ≤ ∑ j ∈ Finset.Icc 1 r, ((missedOnStar D B x j).card : ℝ) := hbal
      _ ≤ (1 + V_val) * MJ := hRHS
      _ ≤ (1 + V_val) * (((starAt F x).card : ℝ) - ((starAt I x).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hMJ_le (le_of_lt h1V_pos)
  -- Divide by `1 + V_val` and subtract `B.card`
  have hkey : ((eParam μ r / A_val - V_val) / (1 + V_val)) * (B.card : ℝ) ≤
      ((starAt F x).card : ℝ) - (I.card : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h1V_pos]
    nlinarith
  exact hkey

/-- **Lemma 3.1**: Auxiliary rank extension balance (both ratio and binomial forms). -/
theorem lemma3_1_gate : Lemma3_1_GateStmt.{u} := by
  intro V _ D I J μ r hD _ hμ hJ hr h2r hIsub hI x hx hxmax
  let B := I \ starAt I x
  have hBcard : ∀ W ∈ B, W.card ≤ r := by
    intro W hWB
    have hWF := hIsub (Finset.mem_sdiff.mp hWB).1
    exact hJ.2.2.2 _ (Finset.mem_filter.mp hWF).2
  have hp0_nn : 0 ≤ p0 μ r := by
    unfold p0
    have : (r : ℝ) < (μ : ℝ) := by exact_mod_cast (by omega : r < μ)
    exact div_nonneg (Nat.cast_nonneg r) (by linarith)
  have hu_nn : 0 ≤ uParam μ r := by
    unfold uParam
    have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have h2 : 2 * (r : ℝ) ≤ (μ : ℝ) := by exact_mod_cast h2r
    exact div_nonneg (by linarith) (by linarith)
  have hAJ_pos : 0 < AJ J μ r := by
    have h1 : (1 : ℝ) ≤ AJ J μ r := by
      unfold AJ
      have hterm := Finset.single_le_sum (f := fun j => (p0 μ r) ^ (r - j))
        (fun j _ => pow_nonneg hp0_nn _) hJ.2.2.1
      simpa using hterm
    linarith
  have hVJ_nn : 0 ≤ VJ J μ r :=
    Finset.sum_nonneg fun j _ => pow_nonneg hu_nn _
  have hAJB_pos : 0 < AJBinom J μ r := by
    have hcr : (0 : ℝ) < (Nat.choose (μ - 1) r : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h1 : (1 : ℝ) ≤ AJBinom J μ r := by
      have hterm := Finset.single_le_sum
        (f := fun j => (Nat.choose (μ - 1) j : ℝ) / (Nat.choose (μ - 1) r : ℝ))
        (fun j _ => div_nonneg (Nat.cast_nonneg _) (le_of_lt hcr)) hJ.2.2.1
      rw [div_self (ne_of_gt hcr)] at hterm
      exact hterm
    linarith
  have hVJB_nn : 0 ≤ VJBinom J μ r :=
    Finset.sum_nonneg fun j _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨?_, ?_⟩
  · exact gate_combine_step hD hμ hJ (by omega) hIsub hI hx hxmax hAJ_pos hVJ_nn
      (by
        rw [AJ, Finset.sum_mul]
        exact Finset.sum_le_sum fun j hj =>
          P_ratio_telescope hD hμ h2r (by omega) x j (hJ.2.1 j hj) (hJ.2.2.2 j hj))
      (by
        rw [VJ, Finset.sum_mul]
        exact Finset.sum_le_sum fun j hj => by
          have hjI := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
          exact M_ratio_telescope hD hμ hBcard h2r hr x j hjI.1 hjI.2)
  · exact gate_combine_step hD hμ hJ (by omega) hIsub hI hx hxmax hAJB_pos hVJB_nn
      (by
        rw [AJBinom, Finset.sum_mul]
        exact Finset.sum_le_sum fun j hj =>
          P_binom_telescope hD hμ (by omega) x j (hJ.2.2.2 j hj))
      (by
        rw [VJBinom, Finset.sum_mul]
        exact Finset.sum_le_sum fun j hj => by
          have hjI := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
          exact M_binom_telescope hD hμ hBcard h2r (by omega) x j hjI.1 hjI.2)

/-! ## Proof of Lemma 3.2 (Discount bound & stability coefficient) -/

lemma cStar_sq_sub : cStar ^ 2 - 4 * cStar + 2 = 0 := by
  unfold cStar
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma sqrt2_gt_one : (1 : ℝ) < Real.sqrt 2 := by
  have h1 : (1 : ℝ) = Real.sqrt 1 := by simp
  rw [h1]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma cStar_gt_three : (3 : ℝ) < cStar := by
  unfold cStar
  linarith [sqrt2_gt_one]

/-- Strict geometric tail bound for `0 < q < 1`:
`∑_{d=0}^{n-1} q^d < 1 / (1 - q)` and `∑_{d=1}^{n-1} q^d < q / (1 - q)`. -/
lemma geom_sum_lt_inv_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    ∑ d ∈ Finset.range n, q ^ d < 1 / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  have hsum : (1 - q) * ∑ d ∈ Finset.range n, q ^ d = 1 - q ^ n := by
    have := geom_sum_mul q n
    linarith
  have hqn : 0 < q ^ n := pow_pos hq0 n
  rw [lt_div_iff₀ h1q]
  linarith

lemma geom_sum_Icc_lt_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    ∑ d ∈ Finset.Icc 1 m, q ^ d < q / (1 - q) := by
  have hrew : ∑ d ∈ Finset.Icc 1 m, q ^ d = q * ∑ d ∈ Finset.range m, q ^ d := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun d => d - 1) ?_ ?_ ?_ ?_
    · intro d hd
      have := Finset.mem_Icc.mp hd
      exact Finset.mem_range.mpr (by omega)
    · intro d₁ hd₁ d₂ hd₂ heq
      dsimp only at heq
      have h1 := Finset.mem_Icc.mp hd₁
      have h2 := Finset.mem_Icc.mp hd₂
      omega
    · intro k hk
      have hk' := Finset.mem_range.mp (Finset.mem_coe.mp hk)
      refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp only; omega
    · intro d hd
      have h1 := (Finset.mem_Icc.mp hd).1
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  rw [hrew]
  calc
    q * ∑ d ∈ Finset.range m, q ^ d < q * (1 / (1 - q)) :=
      mul_lt_mul_of_pos_left (geom_sum_lt_inv_pos hq0 hq1 m) hq0
    _ = q / (1 - q) := by ring

lemma discount_u_div_e {μ r : ℕ} {c : ℝ}
    (hr : 2 ≤ r) (hc3 : 3 < c) (hμ : c * (r : ℝ) ≤ (μ : ℝ)) :
    uParam μ r / eParam μ r < (1 / (c - 2)) / (c - 1) := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hμ_2r1 : 0 < (μ : ℝ) - 2 * (r : ℝ) + 1 := by nlinarith
  have hμ_r1 : 0 < (μ : ℝ) - (r : ℝ) - 1 := by nlinarith
  have hr1 : 0 < (r : ℝ) + 1 := by linarith
  have hrew : uParam μ r / eParam μ r =
      ((r : ℝ) ^ 2 - 1) / (((μ : ℝ) - 2 * (r : ℝ) + 1) * ((μ : ℝ) - (r : ℝ) - 1)) := by
    unfold uParam eParam
    field_simp [ne_of_gt hμ_2r1, ne_of_gt hμ_r1, ne_of_gt hr1]
    ring
  rw [hrew]
  have hden_pos : 0 < ((μ : ℝ) - 2 * (r : ℝ) + 1) * ((μ : ℝ) - (r : ℝ) - 1) :=
    mul_pos hμ_2r1 hμ_r1
  have hfac1 : (c - 2) * (r : ℝ) + 1 ≤ (μ : ℝ) - 2 * (r : ℝ) + 1 := by linarith
  have hfac2 : (c - 1) * (r : ℝ) - 1 ≤ (μ : ℝ) - (r : ℝ) - 1 := by linarith
  have hfac1_pos : 0 ≤ (c - 2) * (r : ℝ) + 1 := by nlinarith
  have hfac2_pos : 0 ≤ (c - 1) * (r : ℝ) - 1 := by nlinarith
  have hden_lb : ((c - 2) * (r : ℝ) + 1) * ((c - 1) * (r : ℝ) - 1) ≤
      ((μ : ℝ) - 2 * (r : ℝ) + 1) * ((μ : ℝ) - (r : ℝ) - 1) :=
    mul_le_mul hfac1 hfac2 hfac2_pos (le_of_lt hμ_2r1)
  have hden_exp : ((c - 2) * (r : ℝ) + 1) * ((c - 1) * (r : ℝ) - 1) =
      (c - 2) * (c - 1) * (r : ℝ) ^ 2 + (r : ℝ) - 1 := by ring
  have h1 : (1 : ℝ) / (c - 2) / (c - 1) = 1 / ((c - 2) * (c - 1)) := by
    field_simp [show c - 2 ≠ 0 by linarith, show c - 1 ≠ 0 by linarith]
  rw [h1, div_lt_div_iff₀ hden_pos (by nlinarith : 0 < (c - 2) * (c - 1))]
  have h2 : (c - 2) * (c - 1) * (r : ℝ) ^ 2 <
      ((μ : ℝ) - 2 * (r : ℝ) + 1) * ((μ : ℝ) - (r : ℝ) - 1) := by linarith
  nlinarith

lemma discount_ab_prod {c : ℝ} (hc3 : 3 < c) (hc_quad : 0 ≤ c ^ 2 - 4 * c + 2)
    (H : Finset ℕ) (hH1 : ∀ d ∈ H, 1 ≤ d) :
    let p : ℝ := 1 / (c - 1)
    let v : ℝ := 1 / (c - 2)
    let h : ℝ := 1 / (c - 3)
    (1 + ∑ d ∈ H, p ^ d) * (h - ∑ d ∈ H, v ^ d) ≤ h := by
  intro p v h
  have hp_pos : 0 < p := div_pos one_pos (by linarith)
  have hv_pos : 0 < v := div_pos one_pos (by linarith)
  have hv_ge_hp : ∀ d : ℕ, 2 ≤ d → h * p ^ d ≤ v ^ d := by
    intro d hd
    have hv_p_gt : 1 < v / p := by
      dsimp [v, p]
      have hrew : (1 / (c - 2)) / (1 / (c - 1)) = (c - 1) / (c - 2) := by
        field_simp [show c - 2 ≠ 0 by linarith, show c - 1 ≠ 0 by linarith]
      rw [hrew, one_lt_div (by linarith : 0 < c - 2)]
      linarith
    have hsq_ge : h ≤ (v / p) ^ 2 := by
      dsimp [h, v, p]
      have hrew : (1 / (c - 2) / (1 / (c - 1))) ^ 2 = (c - 1) ^ 2 / (c - 2) ^ 2 := by
        field_simp [show c - 2 ≠ 0 by linarith, show c - 1 ≠ 0 by linarith]
      rw [hrew, div_le_div_iff₀ (by linarith : 0 < c - 3) (sq_pos_of_pos (by linarith : 0 < c - 2))]
      have hpoly : (c - 3) * (c - 1) ^ 2 - (c - 2) ^ 2 =
          (c - 2) * (c ^ 2 - 4 * c + 2) + ((c - 2) - 1) := by ring
      nlinarith
    have hpow_ge : h ≤ (v / p) ^ d :=
      le_trans hsq_ge (pow_le_pow_right₀ (le_of_lt hv_p_gt) hd)
    rw [div_pow, le_div_iff₀ (pow_pos hp_pos d)] at hpow_ge
    exact hpow_ge
  have h1p_v : h * p ≤ (1 + p) * v := by
    dsimp [h, p, v]
    have h1 : (1 + 1 / (c - 1)) * (1 / (c - 2)) - 1 / (c - 3) * (1 / (c - 1)) =
        (c ^ 2 - 4 * c + 2) / ((c - 1) * (c - 2) * (c - 3)) := by
      field_simp [show c - 1 ≠ 0 by linarith, show c - 2 ≠ 0 by linarith,
        show c - 3 ≠ 0 by linarith]
      ring
    have hnn : 0 ≤ (c ^ 2 - 4 * c + 2) / ((c - 1) * (c - 2) * (c - 3)) :=
      div_nonneg hc_quad (by nlinarith)
    linarith
  let a : ℝ := ∑ d ∈ H, p ^ d
  let b : ℝ := ∑ d ∈ H, v ^ d
  have ha_nn : 0 ≤ a := Finset.sum_nonneg fun d _ => pow_nonneg (le_of_lt hp_pos) d
  suffices hkey : h * a ≤ (1 + a) * b by nlinarith
  by_cases h1H : 1 ∈ H
  · let a' : ℝ := ∑ d ∈ H.erase 1, p ^ d
    let b' : ℝ := ∑ d ∈ H.erase 1, v ^ d
    have ha_eq : a = p + a' := by
      dsimp [a, a']; rw [← Finset.add_sum_erase H _ h1H, pow_one]
    have hb_eq : b = v + b' := by
      dsimp [b, b']; rw [← Finset.add_sum_erase H _ h1H, pow_one]
    have ha'_nn : 0 ≤ a' := Finset.sum_nonneg fun d _ => pow_nonneg (le_of_lt hp_pos) d
    have hb'_ge : h * a' ≤ b' := by
      dsimp [a', b']
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have hd1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
      have hdge1 : 1 ≤ d := hH1 d (Finset.mem_erase.mp hd).2
      exact hv_ge_hp d (by omega)
    have hb'_nn : 0 ≤ b' := Finset.sum_nonneg fun d _ => pow_nonneg (le_of_lt hv_pos) d
    have hterm1 : h * p ≤ (1 + a) * v :=
      le_trans h1p_v (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hv_pos))
    have hterm2 : h * a' ≤ (1 + a) * b' :=
      le_trans hb'_ge (by nlinarith)
    calc
      h * a = h * p + h * a' := by rw [ha_eq]; ring
      _ ≤ (1 + a) * v + (1 + a) * b' := add_le_add hterm1 hterm2
      _ = (1 + a) * b := by rw [hb_eq]; ring
  · have hb_ge : h * a ≤ b := by
      dsimp [a, b]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have hdge1 : 1 ≤ d := hH1 d hd
      have hdne1 : d ≠ 1 := fun heq => h1H (heq ▸ hd)
      exact hv_ge_hp d (by omega)
    have hb_nn : 0 ≤ b := Finset.sum_nonneg fun d _ => pow_nonneg (le_of_lt hv_pos) d
    nlinarith

lemma discount_kCoeff_step {c A V e : ℝ}
    (hc3 : 3 < c) (hc_quad : 0 ≤ c ^ 2 - 4 * c + 2)
    (hA_pos : 0 < A) (hV_nn : 0 ≤ V) (he_pos : 0 < e)
    (hprod_lt : A * V / e < 1 / ((c - 1) * (c - 3)))
    (hden_prod : A * (1 + V) < (c - 1) / (c - 3))
    (he_lb : (2 * c - 3) / 3 ≤ e) :
    kCoeff c < (e / A - V) / (1 + V) := by
  have hc1_ne : c - 1 ≠ 0 := by linarith
  have hc3_ne : c - 3 ≠ 0 := by linarith
  have h1V_pos : 0 < 1 + V := by linarith
  have h1 : 1 - 1 / ((c - 1) * (c - 3)) < 1 - A * V / e := by linarith
  have hnum_eq : 1 - 1 / ((c - 1) * (c - 3)) = (c ^ 2 - 4 * c + 2) / ((c - 1) * (c - 3)) := by
    field_simp [hc1_ne, hc3_ne]; ring
  have hnum_nn : 0 ≤ 1 - 1 / ((c - 1) * (c - 3)) := by
    rw [hnum_eq]; exact div_nonneg hc_quad (mul_nonneg (by linarith) (by linarith))
  have hfg_rew : (e / A - V) / (1 + V) = e * (1 - A * V / e) / (A * (1 + V)) := by
    field_simp [ne_of_gt hA_pos, ne_of_gt he_pos, ne_of_gt h1V_pos]
  have hk_rew : kCoeff c =
      ((2 * c - 3) / 3) * (1 - 1 / ((c - 1) * (c - 3))) / ((c - 1) / (c - 3)) := by
    unfold kCoeff
    rw [hnum_eq]
    field_simp [hc1_ne, hc3_ne]
  rw [hfg_rew, hk_rew]
  have hnum_lt : ((2 * c - 3) / 3) * (1 - 1 / ((c - 1) * (c - 3))) < e * (1 - A * V / e) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right he_lb hnum_nn)
      (mul_lt_mul_of_pos_left h1 he_pos)
  have hden1_pos : 0 < A * (1 + V) := mul_pos hA_pos h1V_pos
  have hden2_pos : 0 < (c - 1) / (c - 3) := div_pos (by linarith) (by linarith)
  have hnum_rhs_nn : 0 ≤ e * (1 - A * V / e) := mul_nonneg (le_of_lt he_pos) (by linarith)
  calc
    ((2 * c - 3) / 3) * (1 - 1 / ((c - 1) * (c - 3))) / ((c - 1) / (c - 3))
      < e * (1 - A * V / e) / ((c - 1) / (c - 3)) := div_lt_div_of_pos_right hnum_lt hden2_pos
    _ ≤ e * (1 - A * V / e) / (A * (1 + V)) :=
        div_le_div_of_nonneg_left hnum_rhs_nn hden1_pos (le_of_lt hden_prod)

/-- **Lemma 3.2**: Discount bound and strict stability coefficient inequality. -/
theorem lemma3_2_discount : Lemma3_2_DiscountStmt := by
  intro J μ r c hJ hr hc hμ
  have hc3 : 3 < c := lt_of_lt_of_le cStar_gt_three hc
  have hz_sq : 2 ≤ (c - 2) ^ 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hz_ge : Real.sqrt 2 ≤ c - 2 := by unfold cStar at hc; linarith
    nlinarith
  have hc_quad : 0 ≤ c ^ 2 - 4 * c + 2 := by nlinarith
  let p : ℝ := 1 / (c - 1)
  let v : ℝ := 1 / (c - 2)
  let h : ℝ := 1 / (c - 3)
  have hp_pos : 0 < p := div_pos one_pos (by linarith)
  have hp_lt1 : p < 1 := by dsimp [p]; rw [div_lt_one (by linarith)]; linarith
  have hv_pos : 0 < v := div_pos one_pos (by linarith)
  have hv_lt1 : v < 1 := by dsimp [v]; rw [div_lt_one (by linarith)]; linarith
  have hh_eq : v / (1 - v) = h := by
    dsimp [v, h]
    have h1v : 1 - 1 / (c - 2) = (c - 3) / (c - 2) := by
      field_simp [show c - 2 ≠ 0 by linarith]; ring
    rw [h1v]
    field_simp [show c - 2 ≠ 0 by linarith, show c - 3 ≠ 0 by linarith]
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hμ_r : 0 < (μ : ℝ) - (r : ℝ) := by nlinarith
  have hμ_2r1 : 0 < (μ : ℝ) - 2 * (r : ℝ) + 1 := by nlinarith
  have hμ_r1 : 0 < (μ : ℝ) - (r : ℝ) - 1 := by nlinarith
  have hr1 : 0 < (r : ℝ) + 1 := by linarith
  have hp0_nn : 0 ≤ p0 μ r := div_nonneg (by linarith) (le_of_lt hμ_r)
  have hp0_le : p0 μ r ≤ p := by
    unfold p0; dsimp [p]
    rw [div_le_div_iff₀ hμ_r (by linarith : 0 < c - 1)]
    nlinarith
  have hu_nn : 0 ≤ uParam μ r := div_nonneg (by linarith) (le_of_lt hμ_2r1)
  have hu_lt : uParam μ r < v := by
    unfold uParam; dsimp [v]
    rw [div_lt_div_iff₀ hμ_2r1 (by linarith : 0 < c - 2)]
    nlinarith
  have he_pos : 0 < eParam μ r := div_pos hμ_r1 hr1
  have hue_lt : uParam μ r / eParam μ r < v / (c - 1) := discount_u_div_e hr hc3 hμ
  have hud_lt : ∀ d : ℕ, 1 ≤ d → (uParam μ r) ^ d / eParam μ r < v ^ d / (c - 1) := by
    intro d hd
    cases d with
    | zero => omega
    | succ d' =>
      rw [pow_succ, pow_succ]
      have hpow : (uParam μ r) ^ d' ≤ v ^ d' := pow_le_pow_left₀ hu_nn (le_of_lt hu_lt) d'
      calc
        (uParam μ r) ^ d' * uParam μ r / eParam μ r
          = (uParam μ r) ^ d' * (uParam μ r / eParam μ r) := by ring
        _ ≤ v ^ d' * (uParam μ r / eParam μ r) :=
            mul_le_mul_of_nonneg_right hpow (div_nonneg hu_nn (le_of_lt he_pos))
        _ < v ^ d' * (v / (c - 1)) :=
            mul_lt_mul_of_pos_left hue_lt (pow_pos hv_pos d')
        _ = v ^ d' * v / (c - 1) := by ring
  let H : Finset ℕ := (J.erase r).image (fun j => r - j)
  let a : ℝ := ∑ d ∈ H, p ^ d
  let b : ℝ := ∑ d ∈ H, v ^ d
  have hHsub : H ⊆ Finset.Icc 1 (r - 1) := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    have hne : j ≠ r := (Finset.mem_erase.mp hj).1
    have hjJ : j ∈ J := (Finset.mem_erase.mp hj).2
    have h1 := hJ.2.1 j hjJ
    have h2 := hJ.2.2.2 j hjJ
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hprod_ab : (1 + a) * (h - b) ≤ h :=
    discount_ab_prod hc3 hc_quad H fun d hd => (Finset.mem_Icc.mp (hHsub hd)).1
  have hAJ_le : AJ J μ r ≤ 1 + a := by
    unfold AJ
    rw [← Finset.add_sum_erase J _ hJ.2.2.1, Nat.sub_self, pow_zero]
    have hinj : Set.InjOn (fun j => r - j) ((J.erase r) : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      have h1 := hJ.2.2.2 j₁ (Finset.mem_erase.mp hj₁).2
      have h2 := hJ.2.2.2 j₂ (Finset.mem_erase.mp hj₂).2
      omega
    have hsum_eq : ∑ j ∈ J.erase r, (p0 μ r) ^ (r - j) ≤ ∑ d ∈ H, p ^ d := by
      dsimp [H]
      rw [Finset.sum_image hinj]
      refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ hp0_nn hp0_le _
    linarith
  have hAJ_pos : 0 < AJ J μ r := by
    have h1 : (1 : ℝ) ≤ AJ J μ r := by
      unfold AJ
      have := Finset.single_le_sum (f := fun j => (p0 μ r) ^ (r - j))
        (fun j _ => pow_nonneg hp0_nn _) hJ.2.2.1
      simpa using this
    linarith
  let Hc : Finset ℕ := (Finset.Icc 1 (r - 1)).filter (fun d => d ∉ H)
  have hVJ_eq_Hc : VJ J μ r = ∑ d ∈ Hc, (uParam μ r) ^ d := by
    unfold VJ
    refine Finset.sum_nbij (fun j => r - j) ?_ ?_ ?_ ?_
    · intro j hj
      have hjI := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      have hjnotJ : j ∉ J := (Finset.mem_filter.mp hj).2
      have hjne : j ≠ r := fun heq => hjnotJ (heq ▸ hJ.2.2.1)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      intro hmem
      obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp hmem
      have hj'J : j' ∈ J := (Finset.mem_erase.mp hj').2
      have hj'le : j' ≤ r := hJ.2.2.2 j' hj'J
      have : j' = j := by omega
      exact hjnotJ (this ▸ hj'J)
    · intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₁).1).2
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₂).1).2
      omega
    · intro d hd
      have hd' := Finset.mem_coe.mp hd
      have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd').1
      have hdnotH : d ∉ H := (Finset.mem_filter.mp hd').2
      refine ⟨r - d, ?_, by dsimp only; omega⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      intro hmem
      apply hdnotH
      refine Finset.mem_image.mpr ⟨r - d, Finset.mem_erase.mpr ⟨by omega, hmem⟩, by omega⟩
    · intro j _; rfl
  have hHc_sum_lt : b + ∑ d ∈ Hc, v ^ d < h := by
    have hunion : H ∪ Hc = Finset.Icc 1 (r - 1) := by
      ext d; simp only [Hc, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (hdH | ⟨hdI, _⟩)
        · exact hHsub hdH
        · exact hdI
      · intro hdI; by_cases hdH : d ∈ H
        · exact Or.inl hdH
        · exact Or.inr ⟨hdI, hdH⟩
    have hdisj : Disjoint H Hc := by
      rw [Finset.disjoint_left]
      intro d hdH hdHc; exact (Finset.mem_filter.mp hdHc).2 hdH
    rw [← Finset.sum_union hdisj, hunion, ← hh_eq]
    exact geom_sum_Icc_lt_pos hv_pos hv_lt1 (r - 1)
  have hVJe_lt : VJ J μ r / eParam μ r < (h - b) / (c - 1) := by
    rw [hVJ_eq_Hc, div_eq_mul_inv, Finset.sum_mul]
    have h1 : ∑ d ∈ Hc, (uParam μ r) ^ d * (eParam μ r)⁻¹ ≤ ∑ d ∈ Hc, v ^ d * (c - 1)⁻¹ := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      simpa only [div_eq_mul_inv] using le_of_lt (hud_lt d hd1)
    have h2 : ∑ d ∈ Hc, v ^ d * (c - 1)⁻¹ < (h - b) / (c - 1) := by
      rw [← Finset.sum_mul, ← div_eq_mul_inv]
      exact div_lt_div_of_pos_right (by linarith) (by linarith)
    exact lt_of_le_of_lt h1 h2
  have hprod_lt : AJ J μ r * VJ J μ r / eParam μ r < 1 / ((c - 1) * (c - 3)) := by
    have hrew1 : AJ J μ r * VJ J μ r / eParam μ r = AJ J μ r * (VJ J μ r / eParam μ r) := by ring
    rw [hrew1]
    have hrew2 : h / (c - 1) = 1 / ((c - 1) * (c - 3)) := by
      dsimp [h]; field_simp [show c - 1 ≠ 0 by linarith, show c - 3 ≠ 0 by linarith]
    have hhb_pos : 0 < h - b := by
      have : 0 ≤ ∑ d ∈ Hc, v ^ d := Finset.sum_nonneg fun d _ => pow_nonneg (le_of_lt hv_pos) d
      linarith
    calc
      AJ J μ r * (VJ J μ r / eParam μ r)
        < AJ J μ r * ((h - b) / (c - 1)) := mul_lt_mul_of_pos_left hVJe_lt hAJ_pos
      _ ≤ (1 + a) * ((h - b) / (c - 1)) :=
          mul_le_mul_of_nonneg_right hAJ_le (div_nonneg (le_of_lt hhb_pos) (by linarith))
      _ = ((1 + a) * (h - b)) / (c - 1) := by ring
      _ ≤ h / (c - 1) := div_le_div_of_nonneg_right hprod_ab (by linarith)
      _ = 1 / ((c - 1) * (c - 3)) := hrew2
  have hle1 : 1 / ((c - 1) * (c - 3)) ≤ (1 : ℝ) := by
    rw [div_le_one (mul_pos (by linarith) (by linarith))]
    nlinarith
  have hAJ_upper : AJ J μ r < 1 / (1 - p) := by
    have ha_lt : a < p / (1 - p) := by
      calc
        a = ∑ d ∈ H, p ^ d := rfl
        _ ≤ ∑ d ∈ Finset.Icc 1 (r - 1), p ^ d :=
            Finset.sum_le_sum_of_subset_of_nonneg hHsub fun _ _ _ => pow_nonneg (le_of_lt hp_pos) _
        _ < p / (1 - p) := geom_sum_Icc_lt_pos hp_pos hp_lt1 (r - 1)
    have h1p : 1 + p / (1 - p) = 1 / (1 - p) := by
      field_simp [show 1 - p ≠ 0 by linarith]; ring
    linarith
  have hVJ_upper : VJ J μ r < h := by
    rw [hVJ_eq_Hc]
    calc
      ∑ d ∈ Hc, (uParam μ r) ^ d
        ≤ ∑ d ∈ Hc, v ^ d := Finset.sum_le_sum fun d _ => pow_le_pow_left₀ hu_nn (le_of_lt hu_lt) d
      _ ≤ ∑ d ∈ Finset.Icc 1 (r - 1), v ^ d :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => pow_nonneg (le_of_lt hv_pos) _
      _ < v / (1 - v) := geom_sum_Icc_lt_pos hv_pos hv_lt1 (r - 1)
      _ = h := hh_eq
  have hVJ_nn : 0 ≤ VJ J μ r := Finset.sum_nonneg fun _ _ => pow_nonneg hu_nn _
  have hden_prod : AJ J μ r * (1 + VJ J μ r) < (c - 1) / (c - 3) := by
    have h1p : 1 - p = (c - 2) / (c - 1) := by
      dsimp [p]; field_simp [show c - 1 ≠ 0 by linarith]; ring
    have h1h : 1 + h = (c - 2) / (c - 3) := by
      dsimp [h]; field_simp [show c - 3 ≠ 0 by linarith]; ring
    have h1 : (1 : ℝ) / (1 - p) * (1 + h) = (c - 1) / (c - 3) := by
      rw [h1p, h1h]
      field_simp [show c - 1 ≠ 0 by linarith, show c - 2 ≠ 0 by linarith,
        show c - 3 ≠ 0 by linarith]
    rw [← h1]
    exact mul_lt_mul'' hAJ_upper (by linarith) (le_of_lt hAJ_pos) (by linarith)
  have he_lb : (2 * c - 3) / 3 ≤ eParam μ r := by
    unfold eParam
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hr1]
    nlinarith
  exact ⟨hprod_lt, hle1,
    discount_kCoeff_step hc3 hc_quad hAJ_pos hVJ_nn he_pos hprod_lt hden_prod he_lb⟩

end HereditaryEKR.AuxDownset

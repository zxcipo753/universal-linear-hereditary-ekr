module

public import HereditaryEKR.SpecGate
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Section 5: Spectral Equality on the Middle Level of the Five-Facet Cycle (Proposition 5.1)

Formalizes Proposition 5.1 for EVERY `r ≥ 2`:
On the 5-facet cycle `D = cycleComplex r` (`μ(D) = 2r`), constructs an explicit
`2 C(2r - 1, r - 1)`-coloring of the complement of the disjointness graph `G` on `D^r`,
and proves `α(G) = ϑ(G) = max_x |D_x^r| = 2 C(2r - 1, r - 1)`.
-/

namespace HereditaryEKR.FiveCycle

open scoped BigOperators
open HereditaryEKR.SpecGate

/-! ## Elementary facts about `Fin 5` and binomial parameters -/

lemma fin5_ne_add_one (i : Fin 5) : i ≠ i + 1 := by
  fin_cases i <;> decide

lemma fin5_pair_inter_cases (i j : Fin 5) (hij : i ≠ j) (k : Fin 5)
    (hk1 : k = i ∨ k = i + 1) (hk2 : k = j ∨ k = j + 1) :
    (k = i ∧ k = j + 1) ∨ (k = i + 1 ∧ k = j) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

lemma fin5_pair_inter_unique (i j : Fin 5) (hij : i ≠ j) (k₁ k₂ : Fin 5)
    (h1i : k₁ = i ∨ k₁ = i + 1) (h1j : k₁ = j ∨ k₁ = j + 1)
    (h2i : k₂ = i ∨ k₂ = i + 1) (h2j : k₂ = j ∨ k₂ = j + 1) :
    k₁ = k₂ := by
  fin_cases i <;> fin_cases j <;> fin_cases k₁ <;> fin_cases k₂ <;> simp_all

/-- Cyclic 3-coloring `0, 1, 0, 1, 2` of the 5 shared vertices. -/
def cycleLabel : Fin 5 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 2

lemma cycleLabel_ne_succ (i : Fin 5) : cycleLabel i ≠ cycleLabel (i + 1) := by
  fin_cases i <;> decide

lemma cycle_binom_identities {r : ℕ} (hr : 2 ≤ r) :
    let d := Nat.choose (2 * r - 1) (r - 1)
    let a := Nat.choose (2 * r - 2) (r - 2)
    let b := Nat.choose (2 * r - 2) (r - 1)
    d = a + b ∧
    Nat.choose (2 * r - 2) r = a ∧
    a ≤ b ∧
    b + 3 * a ≤ 2 * d ∧
    0 < d := by
  intro d a b
  have hd_eq : d = a + b := by
    dsimp [d, a, b]
    have h1 : 2 * r - 1 = (2 * r - 2) + 1 := by omega
    have h2 : r - 1 = (r - 2) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ]
  have hsym : Nat.choose (2 * r - 2) r = a := by
    dsimp [a]
    have h1 := Nat.choose_symm (n := 2 * r - 2) (k := r - 2) (by omega)
    have h2 : 2 * r - 2 - (r - 2) = r := by omega
    rwa [h2] at h1
  have hab : a ≤ b := by
    have habs := Nat.choose_succ_right_eq (2 * r - 2) (r - 2)
    have h1 : r - 2 + 1 = r - 1 := by omega
    have h2 : 2 * r - 2 - (r - 2) = r := by omega
    rw [h1, h2] at habs
    have hmul : (r - 1) * a ≤ (r - 1) * b := by
      have : (r - 1) * a ≤ r * a := Nat.mul_le_mul_right a (by omega)
      dsimp [a, b] at this ⊢
      linarith
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hd_pos : 0 < d := Nat.choose_pos (by omega)
  exact ⟨hd_eq, hsym, hab, by omega, hd_pos⟩

/-! ## Structure of `cycleComplex r` and star cardinalities -/

lemma cycleFacet_card {r : ℕ} (hr : 2 ≤ r) (i : Fin 5) :
    (cycleFacet r i).card = 2 * r := by
  unfold cycleFacet
  have hdisj : Disjoint ({Sum.inl i, Sum.inl (i + 1)} : Finset (CycleVertex r))
      (Finset.univ.image (fun t : Fin (2 * r - 2) => Sum.inr (i, t))) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv2
    simp at hv1
  have hne : (Sum.inl i : CycleVertex r) ≠ Sum.inl (i + 1) := by
    intro h; exact fin5_ne_add_one i (Sum.inl.inj h)
  have hinj : Set.InjOn (fun t : Fin (2 * r - 2) => (Sum.inr (i, t) : CycleVertex r))
      ((Finset.univ : Finset (Fin (2 * r - 2))) : Set (Fin (2 * r - 2))) := by
    intro t₁ _ t₂ _ heq
    exact congrArg Prod.snd (Sum.inr.inj heq)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne,
    Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin]
  omega

lemma cycleFacet_inter_card_le_one {r : ℕ} {i j : Fin 5} (hij : i ≠ j) :
    (cycleFacet r i ∩ cycleFacet r j).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ => ?_
  have extract : ∀ v ∈ cycleFacet r i ∩ cycleFacet r j,
      ∃ k : Fin 5, v = Sum.inl k ∧ (k = i ∨ k = i + 1) ∧ (k = j ∨ k = j + 1) := by
    intro v hv
    have hvi := (Finset.mem_inter.mp hv).1
    have hvj := (Finset.mem_inter.mp hv).2
    unfold cycleFacet at hvi hvj
    rcases Finset.mem_union.mp hvi with h1 | h1 <;>
    rcases Finset.mem_union.mp hvj with h2 | h2
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl
      · rcases h2 with heq | heq
        · exact False.elim (hij (Sum.inl.inj heq))
        · exact ⟨i, rfl, Or.inl rfl, Or.inr (Sum.inl.inj heq)⟩
      · rcases h2 with heq | heq
        · exact ⟨i + 1, rfl, Or.inr rfl, Or.inl (Sum.inl.inj heq)⟩
        · have : i = j := by
            have := Sum.inl.inj heq
            fin_cases i <;> fin_cases j <;> simp_all
          exact False.elim (hij this)
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h2
      simp at h1
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h1
      simp at h2
    · obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨t₂, _, heq⟩ := Finset.mem_image.mp h2
      exact False.elim (hij (congrArg Prod.fst (Sum.inr.inj heq)).symm)
  obtain ⟨k₁, rfl, h1i, h1j⟩ := extract v₁ hv₁
  obtain ⟨k₂, rfl, h2i, h2j⟩ := extract v₂ hv₂
  exact congrArg Sum.inl (fin5_pair_inter_unique i j hij k₁ k₂ h1i h1j h2i h2j)

lemma cycleComplex_isHereditary (r : ℕ) : IsHereditary (cycleComplex r) := by
  intro A B hB hAB
  obtain ⟨i, _, hBi⟩ := Finset.mem_biUnion.mp hB
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
    Finset.mem_powerset.mpr (Finset.Subset.trans hAB (Finset.mem_powerset.mp hBi))⟩

lemma cycleComplex_minFacet {r : ℕ} (hr : 2 ≤ r) : MinFacetEq (cycleComplex r) (2 * r) := by
  refine ⟨?_, cycleFacet r 0, ?_, cycleFacet_card hr 0⟩
  · intro F ⟨hFD, hmax⟩
    obtain ⟨i, _, hFi⟩ := Finset.mem_biUnion.mp hFD
    have heq := hmax (cycleFacet r i)
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩)
      (Finset.mem_powerset.mp hFi)
    rw [← heq, cycleFacet_card hr i]
  · refine ⟨Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0,
      Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩, fun A hAD hsub => ?_⟩
    obtain ⟨i, _, hAi⟩ := Finset.mem_biUnion.mp hAD
    have hAc : A.card ≤ 2 * r := by
      calc A.card ≤ (cycleFacet r i).card := Finset.card_le_card (Finset.mem_powerset.mp hAi)
        _ = 2 * r := cycleFacet_card hr i
    have hF0 : (cycleFacet r 0).card = 2 * r := cycleFacet_card hr 0
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

lemma cycleComplex_support (r : ℕ) : support (cycleComplex r) = Finset.univ := by
  ext v
  simp only [support, cycleComplex, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_powerset,
    true_and, iff_true, id_eq]
  rcases v with i | ⟨i, t⟩
  · exact ⟨cycleFacet r i, ⟨i, Finset.Subset.refl _⟩,
      Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩
  · exact ⟨cycleFacet r i, ⟨i, Finset.Subset.refl _⟩,
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)⟩

lemma cycleComplex_unique_facet {r : ℕ} (hr : 2 ≤ r) {A : Finset (CycleVertex r)}
    (hA : A ∈ level (cycleComplex r) r) :
    ∃! i : Fin 5, A ⊆ cycleFacet r i := by
  have hAD := (Finset.mem_filter.mp hA).1
  have hAc := (Finset.mem_filter.mp hA).2
  obtain ⟨i, _, hAi⟩ := Finset.mem_biUnion.mp hAD
  refine ⟨i, Finset.mem_powerset.mp hAi, fun j hAj => ?_⟩
  by_contra hji
  have hsub : A ⊆ cycleFacet r i ∩ cycleFacet r j :=
    Finset.subset_inter (Finset.mem_powerset.mp hAi) hAj
  have h1 := Finset.card_le_card hsub
  have h2 := cycleFacet_inter_card_le_one (r := r) (Ne.symm hji)
  omega

lemma facet_star_card {r : ℕ} (hr : 2 ≤ r) (i : Fin 5) {v : CycleVertex r}
    (hv : v ∈ cycleFacet r i) :
    (((cycleFacet r i).powersetCard r).filter (fun A => v ∈ A)).card =
      Nat.choose (2 * r - 1) (r - 1) := by
  have hbij : ((cycleFacet r i).powersetCard r).filter (fun A => v ∈ A) =
      (((cycleFacet r i).erase v).powersetCard (r - 1)).image (insert v) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨⟨hsub, hAc⟩, hvA⟩
      refine ⟨A.erase v, ⟨?_, ?_⟩, Finset.insert_erase hvA⟩
      · intro w hw; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, hsub (Finset.mem_erase.mp hw).2⟩
      · rw [Finset.card_erase_of_mem hvA, hAc]
    · rintro ⟨S, ⟨hsub, hSc⟩, rfl⟩
      have hvS : v ∉ S := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
      exact ⟨⟨Finset.insert_subset hv (fun w hw => (Finset.mem_erase.mp (hsub hw)).2),
        by rw [Finset.card_insert_of_notMem hvS, hSc]; omega⟩, Finset.mem_insert_self v S⟩
  have hinj : Set.InjOn (insert v)
      ((((cycleFacet r i).erase v).powersetCard (r - 1)) : Set (Finset (CycleVertex r))) := by
    intro S₁ hS₁ S₂ hS₂ heq
    have h1 : v ∉ S₁ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS₁).1 h)).1 rfl
    have h2 : v ∉ S₂ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS₂).1 h)).1 rfl
    ext w
    by_cases hw : w = v
    · subst hw; exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
    · have := congrArg (fun s => w ∈ s) heq
      simpa [Finset.mem_insert, hw] using this
  rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_powersetCard,
    Finset.card_erase_of_mem hv, cycleFacet_card hr i]

lemma cycleComplex_star_shared {r : ℕ} (hr : 2 ≤ r) (k : Fin 5) :
    (starAt (level (cycleComplex r) r) (Sum.inl k)).card = 2 * Nat.choose (2 * r - 1) (r - 1) := by
  let S_left := ((cycleFacet r k).powersetCard r).filter (fun A => Sum.inl k ∈ A)
  let S_right := ((cycleFacet r (k - 1)).powersetCard r).filter (fun A => Sum.inl k ∈ A)
  have hkne : k ≠ k - 1 := by fin_cases k <;> decide
  have hk_left : (Sum.inl k : CycleVertex r) ∈ cycleFacet r k :=
    Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have hk_right : (Sum.inl k : CycleVertex r) ∈ cycleFacet r (k - 1) := by
    refine Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_))
    have : (k - 1) + 1 = k := sub_add_cancel k 1
    rw [this]
  have heq : starAt (level (cycleComplex r) r) (Sum.inl k) = S_left ∪ S_right := by
    ext A
    simp only [starAt, level, cycleComplex, S_left, S_right, Finset.mem_filter, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨⟨i, hAi⟩, hAc⟩, hkA⟩
      have hkFi : Sum.inl k ∈ cycleFacet r i := hAi hkA
      unfold cycleFacet at hkFi
      rcases Finset.mem_union.mp hkFi with h1 | h1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with heq1 | heq2
        · have hik : k = i := Sum.inl.inj heq1
          subst hik; exact Or.inl ⟨⟨hAi, hAc⟩, hkA⟩
        · have hik : k = i + 1 := Sum.inl.inj heq2
          have hi : i = k - 1 := by rw [hik, add_sub_cancel_right]
          subst hi; exact Or.inr ⟨⟨hAi, hAc⟩, hkA⟩
      · obtain ⟨t, _, heq⟩ := Finset.mem_image.mp h1
        cases heq
    · rintro (⟨⟨hsub, hAc⟩, hkA⟩ | ⟨⟨hsub, hAc⟩, hkA⟩)
      · exact ⟨⟨⟨k, hsub⟩, hAc⟩, hkA⟩
      · exact ⟨⟨⟨k - 1, hsub⟩, hAc⟩, hkA⟩
  have hdisj : Disjoint S_left S_right := by
    rw [Finset.disjoint_left]; intro A h1 h2
    have hsub1 : A ⊆ cycleFacet r k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).1
    have hAc : A.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).2
    have hsub2 : A ⊆ cycleFacet r (k - 1) := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).1
    have hle1 := Finset.card_le_card (Finset.subset_inter hsub1 hsub2)
    have hle2 := cycleFacet_inter_card_le_one (r := r) hkne
    omega
  rw [heq, Finset.card_union_of_disjoint hdisj, facet_star_card hr k hk_left,
    facet_star_card hr (k - 1) hk_right]
  ring

lemma cycleComplex_star_private {r : ℕ} (hr : 2 ≤ r) (i : Fin 5) (t : Fin (2 * r - 2)) :
    (starAt (level (cycleComplex r) r) (Sum.inr (i, t))).card =
      Nat.choose (2 * r - 1) (r - 1) := by
  have ht_mem : (Sum.inr (i, t) : CycleVertex r) ∈ cycleFacet r i :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
  have heq : starAt (level (cycleComplex r) r) (Sum.inr (i, t)) =
      ((cycleFacet r i).powersetCard r).filter (fun A => Sum.inr (i, t) ∈ A) := by
    ext A
    simp only [starAt, level, cycleComplex, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨⟨j, hAj⟩, hAc⟩, htA⟩
      have hmem : Sum.inr (i, t) ∈ cycleFacet r j := hAj htA
      unfold cycleFacet at hmem
      rcases Finset.mem_union.mp hmem with h1 | h1
      · simp at h1
      · obtain ⟨t', _, heq⟩ := Finset.mem_image.mp h1
        have hij : j = i := congrArg Prod.fst (Sum.inr.inj heq)
        subst hij
        exact ⟨⟨hAj, hAc⟩, htA⟩
    · rintro ⟨⟨hsub, hAc⟩, htA⟩
      exact ⟨⟨⟨i, hsub⟩, hAc⟩, htA⟩
  rw [heq, facet_star_card hr i ht_mem]

lemma cycleComplex_maxStarSize {r : ℕ} (hr : 2 ≤ r) :
    maxStarSize (support (cycleComplex r)) (level (cycleComplex r) r) =
      2 * Nat.choose (2 * r - 1) (r - 1) := by
  rw [cycleComplex_support]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun v _ => ?_
    rcases v with k | ⟨i, t⟩
    · rw [cycleComplex_star_shared hr k]
    · rw [cycleComplex_star_private hr i t]; omega
  · calc
      2 * Nat.choose (2 * r - 1) (r - 1)
        = (starAt (level (cycleComplex r) r) (Sum.inl 0)).card :=
            (cycleComplex_star_shared hr 0).symm
      _ ≤ maxStarSize Finset.univ (level (cycleComplex r) r) :=
          Finset.le_sup (f := fun v => (starAt (level (cycleComplex r) r) v).card)
            (Finset.mem_univ (Sum.inl 0))

/-! ## Explicit `2d`-coloring of the complement of the disjointness graph -/

lemma card_filter_Ico_palette (M lo hi : ℕ) (_hlo : lo ≤ hi) (hhi : hi ≤ M) :
    (Finset.univ.filter (fun c : Fin M => lo ≤ c.val ∧ c.val < hi)).card = hi - lo := by
  have hbij : (Finset.univ.filter (fun c : Fin M => lo ≤ c.val ∧ c.val < hi)).card =
      (Finset.Ico lo hi).card := by
    refine Finset.card_bij (fun c _ => c.val) ?_ ?_ ?_
    · intro c hc; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hc).2
    · intro c₁ _ c₂ _ heq; exact Fin.ext heq
    · intro k hk
      have h := Finset.mem_Ico.mp hk
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

/-- Existence of a `2d`-coloring of `Gᶜ` on `level (cycleComplex r) r`:
distinct faces receiving the same color are disjoint. -/
theorem exists_cycle_coloring {r : ℕ} (hr : 2 ≤ r) :
    let Fr := level (cycleComplex r) r
    let d := Nat.choose (2 * r - 1) (r - 1)
    ∃ col : {A : Finset (CycleVertex r) // A ∈ Fr} → Fin (2 * d),
      ∀ A B : {A : Finset (CycleVertex r) // A ∈ Fr},
        A ≠ B → col A = col B → Disjoint A.1 B.1 := by
  intro Fr d
  let a := Nat.choose (2 * r - 2) (r - 2)
  let b := Nat.choose (2 * r - 2) (r - 1)
  obtain ⟨hd_eq, hsym, hab, hfit, hd_pos⟩ := cycle_binom_identities hr
  -- Palette blocks in `Fin (2 * d)`
  let C₀ : Finset (Fin (2 * d)) := Finset.univ.filter (fun c => c.val < b)
  let Bblk : Fin 3 → Finset (Fin (2 * d)) := fun l =>
    Finset.univ.filter (fun c => b + l.val * a ≤ c.val ∧ c.val < b + (l.val + 1) * a)
  have hC0_card : C₀.card = b := by
    have heq : C₀ = Finset.univ.filter (fun c : Fin (2 * d) => 0 ≤ c.val ∧ c.val < b) := by
      ext c; simp [C₀]
    rw [heq, card_filter_Ico_palette (2 * d) 0 b (Nat.zero_le b) (by omega)]; omega
  have hBblk_card : ∀ l : Fin 3, (Bblk l).card = a := by
    intro l
    have hle : b + (l.val + 1) * a ≤ 2 * d := by
      have hl : l.val + 1 ≤ 3 := l.isLt
      have : (l.val + 1) * a ≤ 3 * a := Nat.mul_le_mul_right a hl
      omega
    have := card_filter_Ico_palette (2 * d) (b + l.val * a) (b + (l.val + 1) * a)
      (by nlinarith) hle
    have hsub : b + (l.val + 1) * a - (b + l.val * a) = a := by
      have : (l.val + 1) * a = l.val * a + a := by ring
      omega
    rwa [hsub] at this
  have hdisj_C0_B : ∀ l : Fin 3, Disjoint C₀ (Bblk l) := by
    intro l; rw [Finset.disjoint_left]; intro c h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hdisj_B : ∀ l₁ l₂ : Fin 3, l₁ ≠ l₂ → Disjoint (Bblk l₁) (Bblk l₂) := by
    intro l₁ l₂ hne; rw [Finset.disjoint_left]; intro c h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    have hlt : l₁.val < l₂.val ∨ l₂.val < l₁.val := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    rcases hlt with h | h
    · have : (l₁.val + 1) * a ≤ l₂.val * a := Nat.mul_le_mul_right a h
      omega
    · have : (l₂.val + 1) * a ≤ l₁.val * a := Nat.mul_le_mul_right a h
      omega
  let H : Fin 5 → Finset (Fin (2 * d)) := fun i => C₀ ∪ Bblk (cycleLabel i)
  have hH_card : ∀ i : Fin 5, (H i).card = d := by
    intro i
    rw [Finset.card_union_of_disjoint (hdisj_C0_B _), hC0_card, hBblk_card]
    omega
  -- For each facet `i : Fin 5`, build a facet bijection `colFacet i : (cycleFacet r i).powersetCard r ≃ Fin (2 * d)`
  -- respecting `x_i ∈ A ↔ colFacet i A ∈ H i` and `x_{i+1} ∈ A ↔ colFacet i A ∉ H (i + 1)`
  have hfacet_col : ∀ i : Fin 5,
      ∃ f : {A : Finset (CycleVertex r) // A ∈ (cycleFacet r i).powersetCard r} → Fin (2 * d),
        Function.Injective f ∧
        ∀ A : {A : Finset (CycleVertex r) // A ∈ (cycleFacet r i).powersetCard r},
          (Sum.inl i ∈ A.1 ↔ f A ∈ H i) ∧
          (Sum.inl (i + 1) ∈ A.1 ↔ f A ∉ H (i + 1)) := by
    intro i
    let xi : CycleVertex r := Sum.inl i
    let xj : CycleVertex r := Sum.inl (i + 1)
    let Yi : Finset (CycleVertex r) := Finset.univ.image (fun t : Fin (2 * r - 2) => Sum.inr (i, t))
    have hxij : xi ≠ xj := fun h => fin5_ne_add_one i (Sum.inl.inj h)
    have hYi_card : Yi.card = 2 * r - 2 := by
      have hinj : Set.InjOn (fun t : Fin (2 * r - 2) => (Sum.inr (i, t) : CycleVertex r))
          ((Finset.univ : Finset (Fin (2 * r - 2))) : Set (Fin (2 * r - 2))) := by
        intro t₁ _ t₂ _ heq; exact congrArg Prod.snd (Sum.inr.inj heq)
      rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin]
    have hxi_Yi : xi ∉ Yi := by
      intro h; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h; dsimp [xi] at heq; cases heq
    have hxj_Yi : xj ∉ Yi := by
      intro h; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h; dsimp [xj] at heq; cases heq
    let Fset := (cycleFacet r i).powersetCard r
    let F_both := Fset.filter (fun A => xi ∈ A ∧ xj ∈ A)
    let F_left := Fset.filter (fun A => xi ∈ A ∧ xj ∉ A)
    let F_right := Fset.filter (fun A => xi ∉ A ∧ xj ∈ A)
    let F_neither := Fset.filter (fun A => xi ∉ A ∧ xj ∉ A)
    -- Compute the four face-cell cardinalities: `a, b, b, a`
    have hF_both_card : F_both.card = a := by
      have hbij : F_both.card = (Yi.powersetCard (r - 2)).card := by
        refine Finset.card_bij (fun A _ => (A.erase xi).erase xj) ?_ ?_ ?_
        · intro A hA
          have hsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).1
          have hAc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
          have hxiA := (Finset.mem_filter.mp hA).2.1
          have hxjA := (Finset.mem_filter.mp hA).2.2
          have hxjAer : xj ∈ A.erase xi := Finset.mem_erase.mpr ⟨hxij.symm, hxjA⟩
          refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
          · intro w hw
            have hwxj := (Finset.mem_erase.mp hw).1
            have hwxi := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
            have hwA := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
            rcases Finset.mem_union.mp (hsub hwA) with hpair | hY
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
              rcases hpair with rfl | rfl
              · exact False.elim (hwxi rfl)
              · exact False.elim (hwxj rfl)
            · exact hY
          · rw [Finset.card_erase_of_mem hxjAer, Finset.card_erase_of_mem hxiA, hAc]; omega
        · intro A₁ hA₁ A₂ hA₂ heq
          have h1i := (Finset.mem_filter.mp hA₁).2.1
          have h1j := (Finset.mem_filter.mp hA₁).2.2
          have h2i := (Finset.mem_filter.mp hA₂).2.1
          have h2j := (Finset.mem_filter.mp hA₂).2.2
          have h1j' : xj ∈ A₁.erase xi := Finset.mem_erase.mpr ⟨hxij.symm, h1j⟩
          have h2j' : xj ∈ A₂.erase xi := Finset.mem_erase.mpr ⟨hxij.symm, h2j⟩
          have h3 := congrArg (fun S => insert xi (insert xj S)) heq
          rwa [Finset.insert_erase h1j', Finset.insert_erase h1i,
            Finset.insert_erase h2j', Finset.insert_erase h2i] at h3
        · intro S hS
          have hSYi := (Finset.mem_powersetCard.mp hS).1
          have hSc := (Finset.mem_powersetCard.mp hS).2
          have hxiS : xi ∉ S := fun h => hxi_Yi (hSYi h)
          have hxjS : xj ∉ S := fun h => hxj_Yi (hSYi h)
          have hxi_ins : xi ∉ insert xj S := by simp [hxij, hxiS]
          refine ⟨insert xi (insert xj S), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
              Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
            · exact Finset.insert_subset (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
                (Finset.insert_subset (Finset.mem_union_left _ (Finset.mem_insert_of_mem
                  (Finset.mem_singleton_self _))) (Finset.Subset.trans hSYi Finset.subset_union_right))
            · rw [Finset.card_insert_of_notMem hxi_ins, Finset.card_insert_of_notMem hxjS, hSc]; omega
          · rw [Finset.erase_insert hxi_ins, Finset.erase_insert hxjS]
      rw [hbij, Finset.card_powersetCard, hYi_card]
    have hF_left_card : F_left.card = b := by
      have hbij : F_left.card = (Yi.powersetCard (r - 1)).card := by
        refine Finset.card_bij (fun A _ => A.erase xi) ?_ ?_ ?_
        · intro A hA
          have hsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).1
          have hAc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
          have hxiA := (Finset.mem_filter.mp hA).2.1
          have hxjA := (Finset.mem_filter.mp hA).2.2
          refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_erase_of_mem hxiA, hAc]⟩
          intro w hw
          have hwxi := (Finset.mem_erase.mp hw).1
          have hwA := (Finset.mem_erase.mp hw).2
          rcases Finset.mem_union.mp (hsub hwA) with hpair | hY
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
            rcases hpair with rfl | rfl
            · exact False.elim (hwxi rfl)
            · exact False.elim (hxjA hwA)
          · exact hY
        · intro A₁ hA₁ A₂ hA₂ heq
          have h3 := congrArg (insert xi) heq
          rwa [Finset.insert_erase (Finset.mem_filter.mp hA₁).2.1,
            Finset.insert_erase (Finset.mem_filter.mp hA₂).2.1] at h3
        · intro S hS
          have hSYi := (Finset.mem_powersetCard.mp hS).1
          have hSc := (Finset.mem_powersetCard.mp hS).2
          have hxiS : xi ∉ S := fun h => hxi_Yi (hSYi h)
          have hxjS : xj ∉ S := fun h => hxj_Yi (hSYi h)
          refine ⟨insert xi S, ?_, Finset.erase_insert hxiS⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
            Finset.mem_insert_self _ _, by simp [hxij.symm, hxjS]⟩
          · exact Finset.insert_subset (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
              (Finset.Subset.trans hSYi Finset.subset_union_right)
          · rw [Finset.card_insert_of_notMem hxiS, hSc]; omega
      rw [hbij, Finset.card_powersetCard, hYi_card]
    have hF_right_card : F_right.card = b := by
      have hbij : F_right.card = (Yi.powersetCard (r - 1)).card := by
        refine Finset.card_bij (fun A _ => A.erase xj) ?_ ?_ ?_
        · intro A hA
          have hsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).1
          have hAc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
          have hxiA := (Finset.mem_filter.mp hA).2.1
          have hxjA := (Finset.mem_filter.mp hA).2.2
          refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_erase_of_mem hxjA, hAc]⟩
          intro w hw
          have hwxj := (Finset.mem_erase.mp hw).1
          have hwA := (Finset.mem_erase.mp hw).2
          rcases Finset.mem_union.mp (hsub hwA) with hpair | hY
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
            rcases hpair with rfl | rfl
            · exact False.elim (hxiA hwA)
            · exact False.elim (hwxj rfl)
          · exact hY
        · intro A₁ hA₁ A₂ hA₂ heq
          have h3 := congrArg (insert xj) heq
          rwa [Finset.insert_erase (Finset.mem_filter.mp hA₁).2.2,
            Finset.insert_erase (Finset.mem_filter.mp hA₂).2.2] at h3
        · intro S hS
          have hSYi := (Finset.mem_powersetCard.mp hS).1
          have hSc := (Finset.mem_powersetCard.mp hS).2
          have hxiS : xi ∉ S := fun h => hxi_Yi (hSYi h)
          have hxjS : xj ∉ S := fun h => hxj_Yi (hSYi h)
          refine ⟨insert xj S, ?_, Finset.erase_insert hxjS⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
            by simp [hxij, hxiS], Finset.mem_insert_self _ _⟩
          · exact Finset.insert_subset (Finset.mem_union_left _ (Finset.mem_insert_of_mem
              (Finset.mem_singleton_self _))) (Finset.Subset.trans hSYi Finset.subset_union_right)
          · rw [Finset.card_insert_of_notMem hxjS, hSc]; omega
      rw [hbij, Finset.card_powersetCard, hYi_card]
    have hF_neither_card : F_neither.card = a := by
      have heq : F_neither = Yi.powersetCard r := by
        ext A
        simp only [F_neither, Fset, Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨hsub, hAc⟩, hxiA, hxjA⟩
          refine ⟨fun w hw => ?_, hAc⟩
          rcases Finset.mem_union.mp (hsub hw) with hpair | hY
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
            rcases hpair with rfl | rfl
            · exact False.elim (hxiA hw)
            · exact False.elim (hxjA hw)
          · exact hY
        · rintro ⟨hSYi, hAc⟩
          exact ⟨⟨Finset.Subset.trans hSYi Finset.subset_union_right, hAc⟩,
            fun h => hxi_Yi (hSYi h), fun h => hxj_Yi (hSYi h)⟩
      rw [heq, Finset.card_powersetCard, hYi_card, hsym]
    -- Four disjoint palette cells in `Fin (2 * d)` of sizes `a, b, b, a`
    let P_both := H i ∩ (H (i + 1))ᶜ
    let P_left := H i ∩ H (i + 1)
    let P_right := (H i)ᶜ ∩ (H (i + 1))ᶜ
    let P_neither := (H i)ᶜ ∩ H (i + 1)
    have hlab_ne : cycleLabel i ≠ cycleLabel (i + 1) := cycleLabel_ne_succ i
    have hP_left_eq : P_left = C₀ := by
      ext c; simp only [P_left, H, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h1, h2 | h2⟩
        · exact h1
        · exact h1
        · exact h2
        · exact False.elim (Finset.disjoint_left.mp (hdisj_B _ _ hlab_ne) h1 h2)
      · intro hc; exact ⟨Or.inl hc, Or.inl hc⟩
    have hP_both_eq : P_both = Bblk (cycleLabel i) := by
      ext c; simp only [P_both, H, Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
      constructor
      · rintro ⟨hc0 | hbi, hnot⟩
        · exact False.elim (hnot (Or.inl hc0))
        · exact hbi
      · intro hbi
        refine ⟨Or.inr hbi, ?_⟩
        rintro (hc0 | hbj)
        · exact Finset.disjoint_left.mp (hdisj_C0_B _) hc0 hbi
        · exact Finset.disjoint_left.mp (hdisj_B _ _ hlab_ne) hbi hbj
    have hP_neither_eq : P_neither = Bblk (cycleLabel (i + 1)) := by
      ext c; simp only [P_neither, H, Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
      constructor
      · rintro ⟨hnot, hc0 | hbj⟩
        · exact False.elim (hnot (Or.inl hc0))
        · exact hbj
      · intro hbj
        refine ⟨?_, Or.inr hbj⟩
        rintro (hc0 | hbi)
        · exact Finset.disjoint_left.mp (hdisj_C0_B _) hc0 hbj
        · exact Finset.disjoint_left.mp (hdisj_B _ _ hlab_ne) hbi hbj
    have hP_left_card : P_left.card = b := by rw [hP_left_eq, hC0_card]
    have hP_both_card : P_both.card = a := by rw [hP_both_eq, hBblk_card]
    have hP_neither_card : P_neither.card = a := by rw [hP_neither_eq, hBblk_card]
    have hP_right_card : P_right.card = b := by
      have hu : H i ∪ H (i + 1) = (P_both ∪ P_left) ∪ P_neither := by
        ext c; simp only [P_both, P_left, P_neither, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
        tauto
      have hcard_u : (H i ∪ H (i + 1)).card = b + 2 * a := by
        have := Finset.card_union_add_card_inter (H i) (H (i + 1))
        rw [hH_card i, hH_card (i + 1), show H i ∩ H (i + 1) = P_left from rfl, hP_left_card] at this
        omega
      have hcompl : P_right = (H i ∪ H (i + 1))ᶜ := by
        ext c; simp only [P_right, Finset.mem_inter, Finset.mem_compl, Finset.mem_union]; tauto
      have hsum := Finset.card_compl_add_card (H i ∪ H (i + 1))
      rw [Fintype.card_fin, hcard_u] at hsum
      rw [hcompl]; omega
    -- Choose bijections on each of the 4 cells via `Finset.equivOfCardEq`
    let eBoth : {A // A ∈ F_both} ≃ {c // c ∈ P_both} :=
      Finset.equivOfCardEq (by rw [hF_both_card, hP_both_card])
    let eLeft : {A // A ∈ F_left} ≃ {c // c ∈ P_left} :=
      Finset.equivOfCardEq (by rw [hF_left_card, hP_left_card])
    let eRight : {A // A ∈ F_right} ≃ {c // c ∈ P_right} :=
      Finset.equivOfCardEq (by rw [hF_right_card, hP_right_card])
    let eNeither : {A // A ∈ F_neither} ≃ {c // c ∈ P_neither} :=
      Finset.equivOfCardEq (by rw [hF_neither_card, hP_neither_card])
    let f : {A : Finset (CycleVertex r) // A ∈ Fset} → Fin (2 * d) := fun A =>
      if h1 : xi ∈ A.1 then
        if h2 : xj ∈ A.1 then (eBoth ⟨A.1, Finset.mem_filter.mpr ⟨A.2, h1, h2⟩⟩).1
        else (eLeft ⟨A.1, Finset.mem_filter.mpr ⟨A.2, h1, h2⟩⟩).1
      else
        if h2 : xj ∈ A.1 then (eRight ⟨A.1, Finset.mem_filter.mpr ⟨A.2, h1, h2⟩⟩).1
        else (eNeither ⟨A.1, Finset.mem_filter.mpr ⟨A.2, h1, h2⟩⟩).1
    have hf_mem : ∀ A : {A : Finset (CycleVertex r) // A ∈ Fset},
        (xi ∈ A.1 ↔ f A ∈ H i) ∧ (xj ∈ A.1 ↔ f A ∉ H (i + 1)) := by
      intro A
      dsimp only [f]
      by_cases h1 : xi ∈ A.1 <;> by_cases h2 : xj ∈ A.1
      · simp only [h1, h2, dite_true]
        have hp := (eBoth ⟨A.1, Finset.mem_filter.mpr ⟨A.2, h1, h2⟩⟩).2
        have hHi := (Finset.mem_inter.mp hp).1
        have hHj := Finset.mem_compl.mp (Finset.mem_inter.mp hp).2
        simp [hHi, hHj]
      · simp only [h1, h2, dite_true, dite_false]
        have hp := (eLeft ⟨A.1, Finset.mem_filter.mpr ⟨A.2, h1, h2⟩⟩).2
        have hHi := (Finset.mem_inter.mp hp).1
        have hHj := (Finset.mem_inter.mp hp).2
        simp [hHi, hHj]
      · simp only [h1, h2, dite_true, dite_false]
        have hp := (eRight ⟨A.1, Finset.mem_filter.mpr ⟨A.2, h1, h2⟩⟩).2
        have hHi := Finset.mem_compl.mp (Finset.mem_inter.mp hp).1
        have hHj := Finset.mem_compl.mp (Finset.mem_inter.mp hp).2
        simp [hHi, hHj]
      · simp only [h1, h2, dite_false]
        have hp := (eNeither ⟨A.1, Finset.mem_filter.mpr ⟨A.2, h1, h2⟩⟩).2
        have hHi := Finset.mem_compl.mp (Finset.mem_inter.mp hp).1
        have hHj := (Finset.mem_inter.mp hp).2
        simp [hHi, hHj]
    have hf_inj : Function.Injective f := by
      intro A B heq
      have hA := hf_mem A
      have hB := hf_mem B
      have h1eq : xi ∈ A.1 ↔ xi ∈ B.1 := by rw [hA.1, heq, ← hB.1]
      have h2eq : xj ∈ A.1 ↔ xj ∈ B.1 := by rw [hA.2, heq, ← hB.2]
      apply Subtype.ext
      by_cases h1A : xi ∈ A.1 <;> by_cases h2A : xj ∈ A.1
      · have h1B := h1eq.mp h1A; have h2B := h2eq.mp h2A
        simp only [f, h1A, h2A, h1B, h2B, dite_true] at heq
        exact congrArg (fun s : {S // S ∈ F_both} => s.1) (eBoth.injective (Subtype.ext heq))
      · have h1B := h1eq.mp h1A; have h2B : xj ∉ B.1 := fun h => h2A (h2eq.mpr h)
        simp only [f, h1A, h2A, h1B, h2B, dite_true, dite_false] at heq
        exact congrArg (fun s : {S // S ∈ F_left} => s.1) (eLeft.injective (Subtype.ext heq))
      · have h1B : xi ∉ B.1 := fun h => h1A (h1eq.mpr h); have h2B := h2eq.mp h2A
        simp only [f, h1A, h2A, h1B, h2B, dite_true, dite_false] at heq
        exact congrArg (fun s : {S // S ∈ F_right} => s.1) (eRight.injective (Subtype.ext heq))
      · have h1B : xi ∉ B.1 := fun h => h1A (h1eq.mpr h)
        have h2B : xj ∉ B.1 := fun h => h2A (h2eq.mpr h)
        simp only [f, h1A, h2A, h1B, h2B, dite_false] at heq
        exact congrArg (fun s : {S // S ∈ F_neither} => s.1) (eNeither.injective (Subtype.ext heq))
    exact ⟨f, hf_inj, hf_mem⟩
  choose fFacet hf_inj hf_mem using hfacet_col
  -- Assemble global coloring `col` by dispatching each `A ∈ Fr` to its unique containing facet
  have huniq : ∀ A : {A : Finset (CycleVertex r) // A ∈ Fr},
      ∃ i : Fin 5, A.1 ⊆ cycleFacet r i := fun A =>
    (cycleComplex_unique_facet hr A.2).exists
  let facetOf : {A : Finset (CycleVertex r) // A ∈ Fr} → Fin 5 := fun A => (huniq A).choose
  have hsub_facet : ∀ A : {A : Finset (CycleVertex r) // A ∈ Fr},
      A.1 ∈ (cycleFacet r (facetOf A)).powersetCard r := fun A =>
    Finset.mem_powersetCard.mpr ⟨(huniq A).choose_spec, (Finset.mem_filter.mp A.2).2⟩
  let col : {A : Finset (CycleVertex r) // A ∈ Fr} → Fin (2 * d) :=
    fun A => fFacet (facetOf A) ⟨A.1, hsub_facet A⟩
  refine ⟨col, fun A B hne hcol => ?_⟩
  by_cases hsame : facetOf A = facetOf B
  · exfalso
    have hinj_aux : ∀ (i j : Fin 5) (hA' : A.1 ∈ (cycleFacet r i).powersetCard r)
        (hB' : B.1 ∈ (cycleFacet r j).powersetCard r),
        i = j → fFacet i ⟨A.1, hA'⟩ = fFacet j ⟨B.1, hB'⟩ → A.1 = B.1 := by
      rintro i _ hA' hB' rfl hfeq
      exact congrArg (fun s : {S // S ∈ (cycleFacet r i).powersetCard r} => s.1)
        (hf_inj i hfeq)
    exact hne (Subtype.ext (hinj_aux (facetOf A) (facetOf B) (hsub_facet A) (hsub_facet B)
      hsame hcol))
  · rw [Finset.disjoint_left]
    intro v hvA hvB
    let i := facetOf A
    let j := facetOf B
    have hvFi : v ∈ cycleFacet r i := (huniq A).choose_spec hvA
    have hvFj : v ∈ cycleFacet r j := (huniq B).choose_spec hvB
    have hvi_or_j : ∃ k : Fin 5, v = Sum.inl k ∧ (k = i ∨ k = i + 1) ∧ (k = j ∨ k = j + 1) := by
      unfold cycleFacet at hvFi hvFj
      rcases Finset.mem_union.mp hvFi with h1 | h1 <;>
      rcases Finset.mem_union.mp hvFj with h2 | h2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl
        · rcases h2 with heq | heq
          · exact False.elim (hsame (Sum.inl.inj heq))
          · exact ⟨i, rfl, Or.inl rfl, Or.inr (Sum.inl.inj heq)⟩
        · rcases h2 with heq | heq
          · exact ⟨i + 1, rfl, Or.inr rfl, Or.inl (Sum.inl.inj heq)⟩
          · exact False.elim (hsame (add_right_cancel (Sum.inl.inj heq)))
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2; simp at h1
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; simp at h2
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
        exact False.elim (hsame (congrArg Prod.fst (Sum.inr.inj heq)).symm)
    obtain ⟨k, rfl, hki, hkj⟩ := hvi_or_j
    rcases fin5_pair_inter_cases i j hsame k hki hkj with ⟨rfl, hk⟩ | ⟨hk, rfl⟩
    · have h1 : col A ∈ H i := (hf_mem i ⟨A.1, hsub_facet A⟩).1.mp hvA
      have h2 : col B ∉ H (j + 1) := (hf_mem j ⟨B.1, hsub_facet B⟩).2.mp (hk ▸ hvB)
      rw [← hk, ← hcol] at h2
      exact h2 h1
    · have h1 : col A ∉ H (i + 1) := (hf_mem i ⟨A.1, hsub_facet A⟩).2.mp (hk ▸ hvA)
      have h2 : col B ∈ H j := (hf_mem j ⟨B.1, hsub_facet B⟩).1.mp hvB
      rw [← hk, hcol] at h1
      exact h1 h2

/-! ## Proof of Proposition 5.1 (`α(G) = ϑ(G) = max_x |D_x^r| = 2d`) -/

/-- Cauchy–Schwarz upper bound: a `q`-coloring of `Gᶜ` forces `gramObjective v ≤ q`
for every unit-trace Gram representation `v` of `G`. -/
lemma gramObjective_le_of_compl_coloring {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) {q : ℕ} (col : α → Fin q)
    (hcol : ∀ A B : α, A ≠ B → col A = col B → G.Adj A B)
    {N : ℕ} {v : α → Fin N → ℝ} (hrep : GramRep G N v) :
    gramObjective v ≤ (q : ℝ) := by
  obtain ⟨htrace, horth⟩ := hrep
  let classOf : Fin q → Finset α := fun j => Finset.univ.filter (fun A => col A = j)
  let w : Fin q → Fin N → ℝ := fun j t => ∑ A ∈ classOf j, v A t
  have hsum_split : ∀ t : Fin N, ∑ A : α, v A t = ∑ j : Fin q, w j t := fun t =>
    (Finset.sum_fiberwise_of_maps_to (fun A _ => Finset.mem_univ (col A)) (fun A => v A t)).symm
  have hcs : ∀ t : Fin N, (∑ A : α, v A t) ^ 2 ≤ (q : ℝ) * ∑ j : Fin q, (w j t) ^ 2 := by
    intro t
    rw [hsum_split t]
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q))) (f := fun j => w j t)
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have hclass_orth : ∀ j : Fin q,
      ∑ t : Fin N, (w j t) ^ 2 = ∑ A ∈ classOf j, ∑ t : Fin N, (v A t) ^ 2 := by
    intro j
    let Cj := classOf j
    calc
      ∑ t : Fin N, (w j t) ^ 2
        = ∑ t : Fin N, ∑ A ∈ Cj, ∑ B ∈ Cj, v A t * v B t := by
            refine Finset.sum_congr rfl fun t _ => ?_
            dsimp only [w, Cj]
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun A _ => Finset.mul_sum Cj _ (v A t)
      _ = ∑ A ∈ Cj, ∑ B ∈ Cj, ∑ t : Fin N, v A t * v B t := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun A _ => Finset.sum_comm
      _ = ∑ A ∈ Cj, ∑ B ∈ Cj, if B = A then ∑ t : Fin N, (v A t) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB => ?_
            by_cases hBA : B = A
            · subst hBA; simp only [ite_true]; exact Finset.sum_congr rfl fun t _ => (sq _).symm
            · simp only [hBA, ite_false]
              have hcol_eq : col A = col B :=
                (Finset.mem_filter.mp hA).2.trans (Finset.mem_filter.mp hB).2.symm
              exact horth A B (hcol A B (Ne.symm hBA) hcol_eq)
      _ = ∑ A ∈ Cj, ∑ t : Fin N, (v A t) ^ 2 := by
            refine Finset.sum_congr rfl fun A hA => ?_
            simp [hA]
  unfold gramObjective
  calc
    ∑ t : Fin N, (∑ A : α, v A t) ^ 2
      ≤ ∑ t : Fin N, (q : ℝ) * ∑ j : Fin q, (w j t) ^ 2 :=
          Finset.sum_le_sum fun t _ => hcs t
    _ = (q : ℝ) * ∑ j : Fin q, ∑ t : Fin N, (w j t) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (q : ℝ) * ∑ j : Fin q, ∑ A ∈ classOf j, ∑ t : Fin N, (v A t) ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun j _ => hclass_orth j
    _ = (q : ℝ) * ∑ A : α, ∑ t : Fin N, (v A t) ^ 2 := by
          congr 1
          exact Finset.sum_fiberwise_of_maps_to (fun A _ => Finset.mem_univ (col A))
            (fun A => ∑ t : Fin N, (v A t) ^ 2)
    _ = (q : ℝ) := by rw [htrace, mul_one]

/-- **Proposition 5.1**: Exact Lovász number and independence number on the middle level
of the five-facet cycle for every `r ≥ 2`. -/
theorem proposition5_1_fiveCycle : Proposition5_1_FiveCycleStmt := by
  intro r hr D Fr hne G val
  let d := Nat.choose (2 * r - 1) (r - 1)
  have hd_pos : 0 < d := Nat.choose_pos (by omega)
  have hval_pos : 0 < val := by dsimp [val]; omega
  obtain ⟨col, hcol_valid⟩ := exists_cycle_coloring hr
  -- Lower bound witness: the maximum star `starAt Fr (Sum.inl 0)` of size `2d`
  let starSub : Finset {A : Finset (CycleVertex r) // A ∈ Fr} :=
    Finset.univ.filter (fun A => Sum.inl 0 ∈ A.1)
  have hstarSub_card : starSub.card = val := by
    have hbij : starSub.card = (starAt Fr (Sum.inl 0)).card := by
      refine Finset.card_bij (fun A _ => A.1) ?_ ?_ ?_
      · intro A hA; exact Finset.mem_filter.mpr ⟨A.2, (Finset.mem_filter.mp hA).2⟩
      · intro A₁ _ A₂ _ heq; exact Subtype.ext heq
      · intro B hB
        exact ⟨⟨B, (Finset.mem_filter.mp hB).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hB).2⟩, rfl⟩
    rw [hbij, cycleComplex_star_shared hr 0]
  have hstarSub_indep : G.IsIndepSet (starSub : Set {A : Finset (CycleVertex r) // A ∈ Fr}) := by
    intro A hA B hB _ hadj
    have hA0 : Sum.inl 0 ∈ A.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
    have hB0 : Sum.inl 0 ∈ B.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
    exact Finset.disjoint_left.mp hadj hA0 hB0
  -- Independence number `G.indepNum = val`
  have hindep_eq : G.indepNum = val := by
    refine le_antisymm ?_ ?_
    · unfold SimpleGraph.indepNum
      refine csSup_le ⟨0, ∅, ⟨by simp, by simp⟩⟩ ?_
      rintro n ⟨s, hs⟩
      have hinj : Set.InjOn col (s : Set {A : Finset (CycleVertex r) // A ∈ Fr}) := by
        intro A hA B hB heq
        by_contra hneAB
        have hadj : G.Adj A B := hcol_valid A B hneAB heq
        exact hs.1 hA hB hneAB hadj
      calc
        n = s.card := hs.2.symm
        _ = (s.image col).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin (2 * d))).card := Finset.card_le_card (Finset.subset_univ _)
        _ = val := by rw [Finset.card_univ, Fintype.card_fin]
    · calc
        val = starSub.card := hstarSub_card.symm
        _ ≤ G.indepNum := hstarSub_indep.card_le_indepNum
  -- Lovász number `lovaszTheta G = (val : ℝ)`
  have htheta_eq : lovaszTheta G = (val : ℝ) := by
    let vStar : {A : Finset (CycleVertex r) // A ∈ Fr} → Fin 1 → ℝ :=
      fun A _ => if A ∈ starSub then 1 / Real.sqrt (val : ℝ) else 0
    have hvStar_rep : GramRep G 1 vStar := by
      refine ⟨?_, ?_⟩
      · simp only [Fin.sum_univ_one, vStar]
        have hrew : ∀ A : {A : Finset (CycleVertex r) // A ∈ Fr},
            (if A ∈ starSub then (1 : ℝ) / Real.sqrt (val : ℝ) else 0) ^ 2 =
              if A ∈ starSub then (1 : ℝ) / (val : ℝ) else 0 := by
          intro A
          by_cases hA : A ∈ starSub
          · simp only [hA, ite_true, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg val)]
          · simp [hA]
        simp_rw [hrew, ← Finset.sum_filter]
        have hf : (Finset.univ : Finset {A : Finset (CycleVertex r) // A ∈ Fr}).filter
            (fun A => A ∈ starSub) = starSub := by ext A; simp
        rw [hf, Finset.sum_const, nsmul_eq_mul, hstarSub_card]
        have hval_ne : (val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hval_ne]
      · intro A B hadj
        simp only [Fin.sum_univ_one, vStar]
        by_cases hA : A ∈ starSub
        · have hB : B ∉ starSub := by
            intro hB
            have hneAB : A ≠ B := G.ne_of_adj hadj
            exact hstarSub_indep (Finset.mem_coe.mpr hA) (Finset.mem_coe.mpr hB) hneAB hadj
          simp [hA, hB]
        · simp [hA]
    have hvStar_obj : gramObjective vStar = (val : ℝ) := by
      unfold gramObjective
      simp only [Fin.sum_univ_one, vStar]
      rw [← Finset.sum_filter]
      have hf : (Finset.univ : Finset {A : Finset (CycleVertex r) // A ∈ Fr}).filter
          (fun A => A ∈ starSub) = starSub := by ext A; simp
      rw [hf, Finset.sum_const, nsmul_eq_mul, hstarSub_card, mul_div_assoc', mul_one,
        div_pow, Real.sq_sqrt (Nat.cast_nonneg val)]
      have hval_ne : (val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hval_ne]
    have hupper : ∀ x ∈ {u : ℝ | ∃ (N : ℕ) (v : {A : Finset (CycleVertex r) // A ∈ Fr} → Fin N → ℝ),
        GramRep G N v ∧ u = gramObjective v}, x ≤ (val : ℝ) := by
      rintro _ ⟨N, v, hrep, rfl⟩
      exact gramObjective_le_of_compl_coloring G col hcol_valid hrep
    unfold lovaszTheta
    refine le_antisymm ?_ ?_
    · exact csSup_le ⟨(val : ℝ), 1, vStar, hvStar_rep, hvStar_obj.symm⟩ hupper
    · exact le_csSup ⟨(val : ℝ), hupper⟩ ⟨1, vStar, hvStar_rep, hvStar_obj.symm⟩
  exact ⟨cycleComplex_isHereditary r, cycleComplex_minFacet hr, cycleComplex_maxStarSize hr,
    hindep_eq, htheta_eq⟩

end HereditaryEKR.FiveCycle

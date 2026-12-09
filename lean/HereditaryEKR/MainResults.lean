module

public import HereditaryEKR.SpecGate
public import HereditaryEKR.WalshTrace
public import HereditaryEKR.AuxDownset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Main Results: Theorem 1.1 and Corollaries 1.2, 3.3, 3.4

Formalizes:
- **Theorem 1.1** (`theorem1_1_main`): universal linear hereditary EKR (`μ ≥ (2 + √2)r`),
  unique full-star extremizers, finite-rank stability, and uniform diversity stability;
- **Corollary 1.2** (`corollary1_2_graph`): universal linear Holroyd–Talbot for finite graphs;
- **Corollary 3.3** (`corollary3_3_truncation`): sharp full-truncation threshold `μ ≥ r + 2`
  and non-star tie at `μ = r + 1`;
- **Corollary 3.4** (`corollary3_4_hiltonMilner`): Hilton–Milner deficit bound.
-/

namespace HereditaryEKR.MainResults

open scoped BigOperators
open HereditaryEKR.SpecGate
open HereditaryEKR.WalshTrace
open HereditaryEKR.AuxDownset

universe u

/-! ## Helper lemmas for `kCoeff`, `diversity`, and `r = 1` -/

lemma kCoeff_cStar : kCoeff cStar = 0 := by
  unfold kCoeff
  rw [cStar_sq_sub]
  simp

lemma kCoeff_pos {c : ℝ} (hc : cStar < c) : 0 < kCoeff c := by
  have hc3 : 3 < c := lt_trans cStar_gt_three hc
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hgt : Real.sqrt 2 < c - 2 := by unfold cStar at hc; linarith
  have hquad : 0 < c ^ 2 - 4 * c + 2 := by nlinarith
  unfold kCoeff
  have hnum : 0 < (2 * c - 3) * (c ^ 2 - 4 * c + 2) := mul_pos (by linarith) hquad
  have hden : 0 < 3 * (c - 1) ^ 2 := by nlinarith
  exact div_pos hnum hden

lemma kCoeff_seven_halves : kCoeff (7 / 2 : ℝ) = 4 / 75 := by
  unfold kCoeff
  norm_num

lemma diversity_le_offStar {V : Type u} [DecidableEq V]
    {V₀ : Finset V} {I : Finset (Finset V)} {x : V} (hx : x ∈ V₀) :
    diversity V₀ I ≤ (I \ starAt I x).card := by
  unfold diversity
  exact Nat.sInf_le ⟨x, hx, rfl⟩

lemma two_mul_le_of_cStar {μ r : ℕ} (hμ : cStar * (r : ℝ) ≤ (μ : ℝ)) :
    2 * r ≤ μ := by
  have h3 : (2 : ℝ) ≤ cStar := by linarith [cStar_gt_three]
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have h2r : (2 : ℝ) * (r : ℝ) ≤ (μ : ℝ) := le_trans (mul_le_mul_of_nonneg_right h3 hr) hμ
  exact_mod_cast h2r

/-- Rank-one case of Theorem 1.1 (`r = 1`, hence `J = {1}`). -/
lemma theorem1_1_rank_one {V : Type u} [DecidableEq V]
    {D I : Finset (Finset V)} {J : Finset ℕ}
    (hD : IsHereditary D) (hVne : (support D).Nonempty)
    (hJ : IsRankSet J 1) (hIsub : I ⊆ unionLevels D J) (hI : IsIntersecting I) :
    let F := unionLevels D J
    let Δ := maxStarSize (support D) F
    I.card ≤ Δ ∧
    (I.card = Δ ↔ ∃ x ∈ support D, I = starAt F x ∧ (starAt F x).card = Δ) := by
  intro F Δ
  have hJeq : J = {1} := by
    ext j
    simp only [Finset.mem_singleton]
    constructor
    · intro hj
      have h1 := hJ.2.1 j hj
      have h2 := hJ.2.2.2 j hj
      omega
    · rintro rfl; exact hJ.2.2.1
  have hstar_eq : ∀ x ∈ support D, starAt F x = {{x}} := by
    intro x hx
    ext A
    simp only [starAt, F, unionLevels, hJeq, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hAc⟩, hxA⟩
      obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hAc
      have : x = y := Finset.mem_singleton.mp hxA
      subst this; rfl
    · rintro rfl
      exact ⟨⟨singleton_mem_of_mem_support hD hx, Finset.card_singleton x⟩,
        Finset.mem_singleton_self x⟩
  have hΔ : Δ = 1 := by
    obtain ⟨x₀, hx₀⟩ := hVne
    refine le_antisymm ?_ ?_
    · exact Finset.sup_le fun x hx => by rw [hstar_eq x hx]; simp
    · calc
        1 = (starAt F x₀).card := by rw [hstar_eq x₀ hx₀]; simp
        _ ≤ Δ := Finset.le_sup (f := fun x => (starAt F x).card) hx₀
  have hIle : I.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun A hAI B hBI => ?_
    have hAc : A.card = 1 := by
      have := (Finset.mem_filter.mp (hIsub hAI)).2
      rw [hJeq, Finset.mem_singleton] at this; exact this
    have hBc : B.card = 1 := by
      have := (Finset.mem_filter.mp (hIsub hBI)).2
      rw [hJeq, Finset.mem_singleton] at this; exact this
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hAc
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hBc
    obtain ⟨z, hz⟩ := hI {a} hAI {b} hBI
    have hza : z = a := Finset.mem_singleton.mp (Finset.mem_inter.mp hz).1
    have hzb : z = b := Finset.mem_singleton.mp (Finset.mem_inter.mp hz).2
    rw [← hza, hzb]
  refine ⟨by omega, ?_⟩
  constructor
  · intro hcard
    rw [hΔ] at hcard
    obtain ⟨A, hIA⟩ := Finset.card_eq_one.mp hcard
    have hAI : A ∈ I := hIA ▸ Finset.mem_singleton_self A
    have hAF := hIsub hAI
    have hAD : A ∈ D := (Finset.mem_filter.mp hAF).1
    have hAc : A.card = 1 := by
      have := (Finset.mem_filter.mp hAF).2
      rw [hJeq, Finset.mem_singleton] at this; exact this
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hAc
    have hx : x ∈ support D := Finset.mem_biUnion.mpr ⟨{x}, hAD, Finset.mem_singleton_self x⟩
    refine ⟨x, hx, ?_, ?_⟩
    · rw [hIA, hstar_eq x hx]
    · rw [hstar_eq x hx, hΔ]; simp
  · rintro ⟨x, _, rfl, hsc⟩
    exact hsc

/-! ## Proof of Theorem 1.1 -/

/-- **Theorem 1.1**: Universal linear hereditary Erdős–Ko–Rado theorem. -/
theorem theorem1_1_main : Theorem1_1_MainStmt.{u} := by
  -- Helper proving the finite-gate stability claim for `r ≥ 2`
  have hpart2 :
      ∀ {V : Type u} [DecidableEq V]
        (D I : Finset (Finset V)) (J : Finset ℕ) (μ r : ℕ),
        IsHereditary D → (support D).Nonempty → MinFacetGe D μ →
        IsRankSet J r → 2 ≤ r → cStar * (r : ℝ) ≤ (μ : ℝ) →
        I ⊆ unionLevels D J → IsIntersecting I →
        let F := unionLevels D J
        let Δ := maxStarSize (support D) F
        0 < finiteGateCoeff J μ r ∧
        ∃ x ∈ support D,
          ((starAt F x).card : ℝ) - (I.card : ℝ) ≥
            finiteGateCoeff J μ r * ((I \ starAt I x).card : ℝ) ∧
          (Δ : ℝ) - (I.card : ℝ) ≥ finiteGateCoeff J μ r * ((I \ starAt I x).card : ℝ) ∧
          (Δ : ℝ) - (I.card : ℝ) ≥ finiteGateCoeff J μ r * (diversity (support D) I : ℝ) := by
    intro V _ D I J μ r hD hVne hμ hJ hr hμc hIsub hI F Δ
    have h2r : 2 * r ≤ μ := two_mul_le_of_cStar hμc
    have hdisc := lemma3_2_discount J μ r cStar hJ hr (le_refl cStar) hμc
    have hκpos : 0 < finiteGateCoeff J μ r := by
      have := hdisc.2.2
      rwa [kCoeff_cStar] at this
    obtain ⟨x, hx, hxmax⟩ := exists_maxStar_center hVne (auxDownset D I r)
    have hgate := (lemma3_1_gate D I J μ r hD hVne hμ hJ hr h2r hIsub hI x hx hxmax).1
    have hstar_le_Δ : ((starAt F x).card : ℝ) ≤ (Δ : ℝ) :=
      Nat.cast_le.mpr (Finset.le_sup (f := fun v => (starAt F v).card) hx)
    have hdiv_le : (diversity (support D) I : ℝ) ≤ ((I \ starAt I x).card : ℝ) :=
      Nat.cast_le.mpr (diversity_le_offStar hx)
    refine ⟨hκpos, x, hx, hgate, by linarith, ?_⟩
    have hmul : finiteGateCoeff J μ r * (diversity (support D) I : ℝ) ≤
        finiteGateCoeff J μ r * ((I \ starAt I x).card : ℝ) :=
      mul_le_mul_of_nonneg_left hdiv_le (le_of_lt hκpos)
    linarith
  refine ⟨?_, ?_, ?_, kCoeff_seven_halves⟩
  · -- Part 1: `|I| ≤ Δ` and equality characterization for all `r ≥ 1`
    intro V _ D I J μ r hD hVne hμ hJ hμc hIsub hI F Δ
    have hr1 : 1 ≤ r := hJ.2.1 r hJ.2.2.1
    by_cases hr2 : 2 ≤ r
    · obtain ⟨hκpos, x, hx, hfx, hΔx, _⟩ := hpart2 D I J μ r hD hVne hμ hJ hr2 hμc hIsub hI
      have hBnn : (0 : ℝ) ≤ ((I \ starAt I x).card : ℝ) := Nat.cast_nonneg _
      have hIleR : (I.card : ℝ) ≤ (Δ : ℝ) := by nlinarith
      have hIle : I.card ≤ Δ := by exact_mod_cast hIleR
      refine ⟨hIle, ?_⟩
      constructor
      · intro hcard
        have hBzeroR : ((I \ starAt I x).card : ℝ) = 0 := by
          have hcardR : (I.card : ℝ) = (Δ : ℝ) := by exact_mod_cast hcard
          nlinarith
        have hBzero : (I \ starAt I x).card = 0 := by exact_mod_cast hBzeroR
        have hIsub_star : I ⊆ starAt F x := by
          intro A hAI
          have hAx : A ∈ starAt I x := by
            by_contra hnot
            have : A ∈ I \ starAt I x := Finset.mem_sdiff.mpr ⟨hAI, hnot⟩
            have hpos := Finset.card_pos.mpr ⟨A, this⟩
            omega
          exact Finset.mem_filter.mpr ⟨hIsub hAI, (Finset.mem_filter.mp hAx).2⟩
        have hsc_le : (starAt F x).card ≤ Δ :=
          Finset.le_sup (f := fun v => (starAt F v).card) hx
        have hI_le_sc : I.card ≤ (starAt F x).card := Finset.card_le_card hIsub_star
        have hsc_eq : (starAt F x).card = Δ := by omega
        have hIeq : I = starAt F x :=
          Finset.eq_of_subset_of_card_le hIsub_star (by omega)
        exact ⟨x, hx, hIeq, hsc_eq⟩
      · rintro ⟨y, _, rfl, hyc⟩
        exact hyc
    · have hr_eq : r = 1 := by omega
      subst hr_eq
      exact theorem1_1_rank_one hD hVne hJ hIsub hI
  · -- Part 2: Finite-rank stability at `c = cStar`
    intro V _ D I J μ r hD hVne hμ hJ hr hμc hIsub hI
    obtain ⟨hκpos, x, hx, _, hΔx, hdiv⟩ := hpart2 D I J μ r hD hVne hμ hJ hr hμc hIsub hI
    exact ⟨hκpos, x, hx, hΔx, hdiv⟩
  · -- Part 3: Uniform stability `k(c)` for `c > cStar`
    intro V _ D I J μ r c hD hVne hμ hJ hr hc hμc hIsub hI
    have hμcStar : cStar * (r : ℝ) ≤ (μ : ℝ) := by
      have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      nlinarith
    obtain ⟨_, x, hx, _, hΔx, hdiv⟩ := hpart2 D I J μ r hD hVne hμ hJ hr hμcStar hIsub hI
    have hdisc := lemma3_2_discount J μ r c hJ hr (le_of_lt hc) hμc
    have hklt : kCoeff c < finiteGateCoeff J μ r := hdisc.2.2
    have hkpos : 0 < kCoeff c := kCoeff_pos hc
    have hBnn : (0 : ℝ) ≤ ((I \ starAt I x).card : ℝ) := Nat.cast_nonneg _
    have hdivnn : (0 : ℝ) ≤ (diversity (support D) I : ℝ) := Nat.cast_nonneg _
    refine ⟨hkpos, x, hx, ?_, ?_⟩
    · nlinarith
    · nlinarith

/-! ## Proof of Corollary 1.2 (Holroyd–Talbot for graphs) -/

lemma support_indepFamily {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    support (indepFamily G) = Finset.univ := by
  ext v
  simp only [support, Finset.mem_biUnion, Finset.mem_univ, iff_true, id_eq]
  refine ⟨{v}, ?_, Finset.mem_singleton_self v⟩
  simp only [indepFamily, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.coe_singleton]
  exact Set.pairwise_singleton v _

/-- **Corollary 1.2**: Universal linear Holroyd–Talbot theorem for independent sets of graphs. -/
theorem corollary1_2_graph : Corollary1_2_GraphStmt.{u} := by
  intro V _ _ _ G _ I J μ r hmax hJ hμc F Δ hIsub hI
  have hD : IsHereditary (indepFamily G) := indepFamily_isHereditary G
  have hsupp : support (indepFamily G) = Finset.univ := support_indepFamily G
  have hVne : (support (indepFamily G)).Nonempty := by rw [hsupp]; exact Finset.univ_nonempty
  have hμ : MinFacetGe (indepFamily G) μ := by
    intro F₀ hF₀
    exact hmax F₀ ((indepFamily_isFacet_iff G F₀).mp hF₀)
  have h1 := theorem1_1_main.1 (indepFamily G) I J μ r hD hVne hμ hJ hμc hIsub hI
  rw [hsupp] at h1
  refine ⟨h1.1, ?_, ?_⟩
  · rw [h1.2]
    constructor
    · rintro ⟨x, _, hEq, hCard⟩; exact ⟨x, hEq, hCard⟩
    · rintro ⟨x, hEq, hCard⟩; exact ⟨x, Finset.mem_univ x, hEq, hCard⟩
  · intro c hr hc hμc'
    have h3 := theorem1_1_main.2.2.1 (indepFamily G) I J μ r c hD hVne hμ hJ hr hc hμc' hIsub hI
    rw [hsupp] at h3
    obtain ⟨_, x, _, _, hdiv⟩ := h3
    exact hdiv

/-! ## Proof of Corollary 3.3 (Sharp full truncation threshold) -/

/-- Exact star size `(D_{≤ r})_x` in the `(r + 1)`-simplex equals `2^r - 1`. -/
lemma simplex_trunc_star_card (r : ℕ) (x : Fin (r + 1)) :
    (starAt (truncation (Finset.univ : Finset (Fin (r + 1))).powerset r) x).card = 2 ^ r - 1 := by
  let S := starAt (truncation (Finset.univ : Finset (Fin (r + 1))).powerset r) x
  let allX := (Finset.univ : Finset (Finset (Fin (r + 1)))).filter (fun A => x ∈ A)
  have hSeq : S = allX.erase Finset.univ := by
    ext A
    simp only [S, allX, starAt, truncation, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and, Finset.mem_erase, Finset.mem_univ]
    constructor
    · rintro ⟨hcard, hxA⟩
      refine ⟨?_, hxA⟩
      intro huniv
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    · rintro ⟨hne, hxA⟩
      refine ⟨?_, hxA⟩
      have hlt : A.card < (Finset.univ : Finset (Fin (r + 1))).card :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
      rw [Finset.card_univ, Fintype.card_fin] at hlt
      omega
  have hallX_card : allX.card = 2 ^ r := by
    have hbij : allX = ((Finset.univ : Finset (Fin (r + 1))).erase x).powerset.image (insert x) := by
      ext A
      simp only [allX, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_powerset]
      constructor
      · intro hxA
        refine ⟨A.erase x, ?_, Finset.insert_erase hxA⟩
        intro y hy
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ y⟩
      · rintro ⟨T, _, rfl⟩
        exact Finset.mem_insert_self x T
    have hinj : Set.InjOn (insert x)
        ((((Finset.univ : Finset (Fin (r + 1))).erase x).powerset) : Set (Finset (Fin (r + 1)))) := by
      intro T₁ hT₁ T₂ hT₂ heq
      have h1 : x ∉ T₁ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₁ h)).1 rfl
      have h2 : x ∉ T₂ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₂ h)).1 rfl
      ext y
      by_cases hy : y = x
      · subst hy; exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
      · have := congrArg (fun s => y ∈ s) heq
        simpa [Finset.mem_insert, hy] using this
    rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_powerset,
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
    simp
  have huniv_in : (Finset.univ : Finset (Fin (r + 1))) ∈ allX := by
    simp [allX]
  change S.card = 2 ^ r - 1
  rw [hSeq, Finset.card_erase_of_mem huniv_in, hallX_card]

/-- **Corollary 3.3**: Full truncation threshold `μ ≥ r + 2`, weak bound, and `μ = r + 1` tie. -/
theorem corollary3_3_truncation : Corollary3_3_TruncationStmt.{u} := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Strictness for `r ≥ 2`, `μ ≥ r + 2`
    intro V _ D I μ r hD hVne hμ hr hμr2 hIsub hI F Δ
    let J := Finset.Icc 1 r
    have hJ : IsRankSet J r := by
      refine ⟨⟨r, Finset.mem_Icc.mpr ⟨by omega, le_refl r⟩⟩, ?_,
        Finset.mem_Icc.mpr ⟨by omega, le_refl r⟩, ?_⟩
      · intro j hj; exact (Finset.mem_Icc.mp hj).1
      · intro j hj; exact (Finset.mem_Icc.mp hj).2
    have hIpos : I ⊆ unionLevels D J := by
      intro A hAI
      have hAtr := hIsub hAI
      have hAD : A ∈ D := (Finset.mem_filter.mp hAtr).1
      have hAle : A.card ≤ r := (Finset.mem_filter.mp hAtr).2
      have hAne : A.Nonempty := (hI A hAI A hAI).mono Finset.inter_subset_left
      exact Finset.mem_filter.mpr ⟨hAD, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hAne, hAle⟩⟩
    have hstar_eq : ∀ x : V, starAt F x = starAt (unionLevels D J) x := by
      intro x
      ext A
      simp only [F, starAt, truncation, unionLevels, J, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hAD, hAle⟩, hxA⟩
        exact ⟨⟨hAD, ⟨Finset.card_pos.mpr ⟨x, hxA⟩, hAle⟩⟩, hxA⟩
      · rintro ⟨⟨hAD, ⟨_, hAle⟩⟩, hxA⟩
        exact ⟨⟨hAD, hAle⟩, hxA⟩
    have hΔ_eq : Δ = maxStarSize (support D) (unionLevels D J) := by
      unfold Δ maxStarSize
      refine Finset.sup_congr rfl fun x _ => congrArg Finset.card (hstar_eq x)
    obtain ⟨x, hx, hxmax⟩ := exists_maxStar_center hVne (auxDownset D I r)
    have hAJB_pos : 0 < AJBinom J μ r := by
      have hcr : (0 : ℝ) < (Nat.choose (μ - 1) r : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have h1 : (1 : ℝ) ≤ AJBinom J μ r := by
        unfold AJBinom
        have hterm := Finset.single_le_sum
          (f := fun j => (Nat.choose (μ - 1) j : ℝ) / (Nat.choose (μ - 1) r : ℝ))
          (fun j _ => div_nonneg (Nat.cast_nonneg _) (le_of_lt hcr)) hJ.2.2.1
        rw [div_self (ne_of_gt hcr)] at hterm
        exact hterm
      linarith
    have hM_empty : (Finset.Icc 1 r).filter (fun j => j ∉ J) = ∅ := by
      ext j; simp [J]
    have hgate := gate_combine_step hD hμ hJ (by omega) hIpos hI hx hxmax hAJB_pos (le_refl 0)
      (by
        rw [AJBinom, Finset.sum_mul]
        exact Finset.sum_le_sum fun j hj =>
          P_binom_telescope hD hμ (by omega) x j (hJ.2.2.2 j hj))
      (by simp [hM_empty])
    have he_pos : 0 < eParam μ r := by
      unfold eParam
      have h1 : (r : ℝ) + 2 ≤ (μ : ℝ) := by exact_mod_cast hμr2
      exact div_pos (by linarith) (by positivity)
    have hcoeff_pos : 0 < (eParam μ r / AJBinom J μ r - 0) / (1 + 0) := by
      simp only [sub_zero, add_zero, div_one]
      exact div_pos he_pos hAJB_pos
    dsimp only at hgate
    rw [← hstar_eq x] at hgate
    have hsc_le : (starAt F x).card ≤ Δ :=
      Finset.le_sup (f := fun v => (starAt F v).card) hx
    have hIleR : (I.card : ℝ) ≤ (Δ : ℝ) := by
      have h1 : ((starAt F x).card : ℝ) ≤ (Δ : ℝ) := Nat.cast_le.mpr hsc_le
      have hBnn : (0 : ℝ) ≤ ((I \ starAt I x).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    refine ⟨by exact_mod_cast hIleR, ?_⟩
    constructor
    · intro hcard
      have hBzeroR : ((I \ starAt I x).card : ℝ) = 0 := by
        have h1 : ((starAt F x).card : ℝ) ≤ (Δ : ℝ) := Nat.cast_le.mpr hsc_le
        have hcardR : (I.card : ℝ) = (Δ : ℝ) := by exact_mod_cast hcard
        have hBnn : (0 : ℝ) ≤ ((I \ starAt I x).card : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hBzero : (I \ starAt I x).card = 0 := by exact_mod_cast hBzeroR
      have hIsub_star : I ⊆ starAt F x := by
        intro A hAI
        have hAx : A ∈ starAt I x := by
          by_contra hnot
          have hpos := Finset.card_pos.mpr ⟨A, Finset.mem_sdiff.mpr ⟨hAI, hnot⟩⟩
          omega
        exact Finset.mem_filter.mpr ⟨hIsub hAI, (Finset.mem_filter.mp hAx).2⟩
      have hIle_sc : I.card ≤ (starAt F x).card := Finset.card_le_card hIsub_star
      have hsc_eq : (starAt F x).card = Δ := by omega
      exact ⟨x, hx, Finset.eq_of_subset_of_card_le hIsub_star (by omega), hsc_eq⟩
    · rintro ⟨y, _, rfl, hyc⟩
      exact hyc
  · -- Part 2: Weak bound without any `μ` hypothesis via Lemma 2.1
    intro V _ D I r hD hIsub hI
    have htr_her : IsHereditary (truncation D r) := by
      intro A B hB hAB
      have hBD := (Finset.mem_filter.mp hB).1
      have hBcard := (Finset.mem_filter.mp hB).2
      exact Finset.mem_filter.mpr ⟨hD hBD hAB, le_trans (Finset.card_le_card hAB) hBcard⟩
    have hle1 := chvatal_downset (truncation D r) I htr_her hIsub hI
    have hsupp_sub : support (truncation D r) ⊆ support D := by
      intro x hx
      obtain ⟨A, hAtr, hxA⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨A, (Finset.mem_filter.mp hAtr).1, hxA⟩
    have hle2 : maxStarSize (support (truncation D r)) (truncation D r) ≤
        maxStarSize (support D) (truncation D r) :=
      Finset.sup_le fun x hx => Finset.le_sup (f := fun v => (starAt (truncation D r) v).card)
        (hsupp_sub hx)
    exact le_trans hle1 hle2
  · -- Part 3: Sharpness non-star tie at `μ = r + 1`
    intro r hr
    let D : Finset (Finset (Fin (r + 1))) := (Finset.univ : Finset (Fin (r + 1))).powerset
    let p0 : Fin (r + 1) := ⟨0, by omega⟩
    let p1 : Fin (r + 1) := ⟨1, by omega⟩
    let p2 : Fin (r + 1) := ⟨2, by omega⟩
    have hp01 : p0 ≠ p1 := by intro h; have := congrArg Fin.val h; simp [p0, p1] at this
    have hp02 : p0 ≠ p2 := by intro h; have := congrArg Fin.val h; simp [p0, p2] at this
    have hp12 : p1 ≠ p2 := by intro h; have := congrArg Fin.val h; simp [p1, p2] at this
    let T3 : Finset (Fin (r + 1)) := {p0, p1, p2}
    have hT3_card : T3.card = 3 := by
      simp [T3, hp01, hp02, hp12]
    let U : Finset (Finset (Fin (r + 1))) :=
      Finset.univ.filter (fun A => 2 ≤ (A ∩ T3).card)
    let I : Finset (Finset (Fin (r + 1))) := U.erase Finset.univ
    have hDher : IsHereditary D := by
      intro A B _ _; exact Finset.mem_powerset.mpr (Finset.subset_univ A)
    have hDsupp : support D = Finset.univ := by
      ext x
      simp only [support, D, Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_univ,
        iff_true, id_eq]
      exact ⟨Finset.univ, Finset.Subset.refl _, Finset.mem_univ x⟩
    have hMinFacet : MinFacetEq D (r + 1) := by
      refine ⟨?_, Finset.univ, ?_, by simp⟩
      · intro F ⟨_, hmax⟩
        have heq : Finset.univ = F :=
          hmax Finset.univ (Finset.mem_powerset.mpr (Finset.Subset.refl _)) (Finset.subset_univ F)
        rw [← heq]; simp
      · refine ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), fun A _ hsub => ?_⟩
        exact Finset.Subset.antisymm (Finset.subset_univ A) hsub
    have hIsub : I ⊆ truncation D r := by
      intro A hAI
      have hne : A ≠ Finset.univ := (Finset.mem_erase.mp hAI).1
      have hlt : A.card < (Finset.univ : Finset (Fin (r + 1))).card :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
      rw [Finset.card_univ, Fintype.card_fin] at hlt
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ A), by omega⟩
    have hIint : IsIntersecting I := by
      intro A hAI B hBI
      have hA2 : 2 ≤ (A ∩ T3).card := (Finset.mem_filter.mp (Finset.mem_erase.mp hAI).2).2
      have hB2 : 2 ≤ (B ∩ T3).card := (Finset.mem_filter.mp (Finset.mem_erase.mp hBI).2).2
      have hunion_sub : (A ∩ T3) ∪ (B ∩ T3) ⊆ T3 :=
        Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
      have hunion_le : ((A ∩ T3) ∪ (B ∩ T3)).card ≤ 3 :=
        hT3_card ▸ Finset.card_le_card hunion_sub
      have hinter_eq : (A ∩ T3) ∩ (B ∩ T3) = (A ∩ B) ∩ T3 := by
        ext x; simp only [Finset.mem_inter]; tauto
      have hadd := Finset.card_union_add_card_inter (A ∩ T3) (B ∩ T3)
      rw [hinter_eq] at hadd
      have hpos : 0 < ((A ∩ B) ∩ T3).card := by omega
      exact (Finset.card_pos.mp hpos).mono Finset.inter_subset_left
    have hUcard : U.card = 2 ^ r := by
      let Uc : Finset (Finset (Fin (r + 1))) :=
        Finset.univ.filter (fun A => (A ∩ T3).card < 2)
      have hdisj : Disjoint U Uc := by
        rw [Finset.disjoint_left]
        intro A hA1 hA2
        have := (Finset.mem_filter.mp hA1).2
        have := (Finset.mem_filter.mp hA2).2
        omega
      have hunion : U ∪ Uc = Finset.univ := by
        ext A; simp only [U, Uc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        omega
      have hcard_add : U.card + Uc.card = 2 ^ (r + 1) := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_finset,
          Fintype.card_fin]
      have hcompl_card : ∀ A : Finset (Fin (r + 1)), (Aᶜ ∩ T3).card + (A ∩ T3).card = 3 := by
        intro A
        have hd : Disjoint (Aᶜ ∩ T3) (A ∩ T3) := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          exact Finset.mem_compl.mp (Finset.mem_inter.mp hy1).1 (Finset.mem_inter.mp hy2).1
        have hu : (Aᶜ ∩ T3) ∪ (A ∩ T3) = T3 := by
          ext y
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
          tauto
        rw [← Finset.card_union_of_disjoint hd, hu, hT3_card]
      have hbij : Uc.card = U.card := by
        refine Finset.card_bij (fun A _ => Aᶜ) ?_ ?_ ?_
        · intro A hA
          have hlt : (A ∩ T3).card < 2 := (Finset.mem_filter.mp hA).2
          have hsum := hcompl_card A
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        · intro A₁ _ A₂ _ heq
          exact compl_injective heq
        · intro B hB
          have hge : 2 ≤ (B ∩ T3).card := (Finset.mem_filter.mp hB).2
          have hsum := hcompl_card B
          refine ⟨Bᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, compl_compl B⟩
      have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
      omega
    have huniv_U : (Finset.univ : Finset (Fin (r + 1))) ∈ U := by
      simp [U, hT3_card]
    have hIcard : I.card = 2 ^ r - 1 := by
      rw [Finset.card_erase_of_mem huniv_U, hUcard]
    have hmaxStar : maxStarSize (support D) (truncation D r) = 2 ^ r - 1 := by
      rw [hDsupp]
      refine le_antisymm ?_ ?_
      · exact Finset.sup_le fun x _ => le_of_eq (simplex_trunc_star_card r x)
      · calc
          2 ^ r - 1 = (starAt (truncation D r) p0).card := (simplex_trunc_star_card r p0).symm
          _ ≤ maxStarSize Finset.univ (truncation D r) :=
              Finset.le_sup (f := fun x => (starAt (truncation D r) x).card) (Finset.mem_univ p0)
    have hpair_mem : ∀ a b : Fin (r + 1), a ≠ b → a ∈ T3 → b ∈ T3 → ({a, b} : Finset (Fin (r + 1))) ∈ I := by
      intro a b hab ha hb
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · intro heq
        have hcard := congrArg Finset.card heq
        rw [Finset.card_pair hab, Finset.card_univ, Fintype.card_fin] at hcard
        omega
      · have hinter : ({a, b} : Finset (Fin (r + 1))) ∩ T3 = {a, b} := by
          ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun h => h.1
          · rintro (rfl | rfl) <;> simp [ha, hb]
        rw [hinter, Finset.card_pair hab]
    have hno_center : ∀ x : Fin (r + 1), ∃ A ∈ I, x ∉ A := by
      intro x
      by_cases hx0 : x = p0
      · subst hx0
        refine ⟨{p1, p2}, hpair_mem p1 p2 hp12 (by simp [T3]) (by simp [T3]), ?_⟩
        simp [hp01, hp02]
      · by_cases hx1 : x = p1
        · subst hx1
          refine ⟨{p0, p2}, hpair_mem p0 p2 hp02 (by simp [T3]) (by simp [T3]), ?_⟩
          simp [hp01.symm, hp12]
        · refine ⟨{p0, p1}, hpair_mem p0 p1 hp01 (by simp [T3]) (by simp [T3]), ?_⟩
          simp [hx0, hx1]
    exact ⟨D, I, hDher, by rw [hDsupp]; exact ⟨p0, Finset.mem_univ p0⟩, hMinFacet,
      hIsub, hIint, hIcard, by rw [hIcard, hmaxStar], hno_center⟩

/-! ## Proof of Corollary 3.4 (Hilton–Milner type deficit) -/

/-- Lower bound on `M_J = ∑_{j ∈ J} M_j` whenever some witness `W ∈ B` exists. -/
lemma sum_M_ge_choose {V : Type u} [DecidableEq V]
    {D B : Finset (Finset V)} {J : Finset ℕ} {μ r : ℕ}
    (hD : IsHereditary D) (hμ : MinFacetGe D μ) (hJ : IsRankSet J r)
    {x : V} (hx : x ∈ support D)
    {W : Finset V} (hWB : W ∈ B) (hWcard : W.card ≤ r) (hxW : x ∉ W) :
    ∑ j ∈ J, Nat.choose (μ - r - 1) (j - 1) ≤
      ∑ j ∈ J, (missedOnStar D B x j).card := by
  obtain ⟨F₀, hF₀, hxF₀⟩ := exists_facet_mem hx
  have hF₀card : μ ≤ F₀.card := hμ F₀ hF₀
  let avail := F₀ \ insert x W
  have havail_card : μ - r - 1 ≤ avail.card := by
    dsimp only [avail]
    have h1 : F₀.card - (insert x W).card ≤ (F₀ \ insert x W).card := Finset.le_card_sdiff _ _
    have h2 : (insert x W).card = W.card + 1 := Finset.card_insert_of_notMem hxW
    omega
  refine Finset.sum_le_sum fun j hjJ => ?_
  have hj1 : 1 ≤ j := hJ.2.1 j hjJ
  let faces := (avail.powersetCard (j - 1)).image (insert x)
  have hsub : faces ⊆ missedOnStar D B x j := by
    intro A hA
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
    have hSsub : S ⊆ avail := (Finset.mem_powersetCard.mp hS).1
    have hScard : S.card = j - 1 := (Finset.mem_powersetCard.mp hS).2
    have hxS : x ∉ S := fun hx' =>
      (Finset.mem_sdiff.mp (hSsub hx')).2 (Finset.mem_insert_self x W)
    have hSsubF₀ : S ⊆ F₀ := fun y hy => (Finset.mem_sdiff.mp (hSsub hy)).1
    have hDisjSW : Disjoint S W := by
      rw [Finset.disjoint_left]
      intro y hyS hyW
      exact (Finset.mem_sdiff.mp (hSsub hyS)).2 (Finset.mem_insert_of_mem hyW)
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, Finset.mem_insert_self x S, ?_⟩
    · exact hD hF₀.1 (Finset.insert_subset hxF₀ hSsubF₀)
    · rw [Finset.card_insert_of_notMem hxS, hScard]; omega
    · exact ⟨W, hWB, Finset.disjoint_insert_left.mpr ⟨hxW, hDisjSW⟩⟩
  have hinj : Set.InjOn (insert x) ((avail.powersetCard (j - 1)) : Set (Finset V)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    have h1 : x ∉ S₁ := fun hx' =>
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hS₁).1 hx')).2 (Finset.mem_insert_self x W)
    have h2 : x ∉ S₂ := fun hx' =>
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hS₂).1 hx')).2 (Finset.mem_insert_self x W)
    ext y
    by_cases hy : y = x
    · subst hy; exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
    · have := congrArg (fun s => y ∈ s) heq
      simpa [Finset.mem_insert, hy] using this
  calc
    Nat.choose (μ - r - 1) (j - 1) ≤ Nat.choose avail.card (j - 1) :=
      Nat.choose_le_choose (j - 1) havail_card
    _ = (avail.powersetCard (j - 1)).card := (Finset.card_powersetCard (j - 1) avail).symm
    _ = faces.card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (missedOnStar D B x j).card := Finset.card_le_card hsub

/-- **Corollary 3.4**: Hilton–Milner type deficit bound. -/
theorem corollary3_4_hiltonMilner : Corollary3_4_HiltonMilnerStmt.{u} := by
  have hpart1 :
      ∀ {V : Type u} [DecidableEq V]
        (D I : Finset (Finset V)) (J : Finset ℕ) (μ r : ℕ),
        IsHereditary D → (support D).Nonempty → MinFacetGe D μ →
        IsRankSet J r → 2 ≤ r → cStar * (r : ℝ) ≤ (μ : ℝ) →
        I ⊆ unionLevels D J → IsIntersecting I → HasCoveringNumGeTwo I →
        let F := unionLevels D J
        let Δ := maxStarSize (support D) F
        let κ := finiteGateCoeff J μ r
        0 < κ ∧
        (Δ : ℝ) - (I.card : ℝ) ≥
          (κ / (1 + κ)) * ∑ j ∈ J, (Nat.choose (μ - r - 1) (j - 1) : ℝ) := by
    intro V _ D I J μ r hD hVne hμ hJ hr hμc hIsub hI hcov F Δ κ
    have h2r : 2 * r ≤ μ := two_mul_le_of_cStar hμc
    have hdisc := lemma3_2_discount J μ r cStar hJ hr (le_refl cStar) hμc
    have hκpos : 0 < κ := by
      have := hdisc.2.2; rwa [kCoeff_cStar] at this
    obtain ⟨x, hx, hxmax⟩ := exists_maxStar_center hVne (auxDownset D I r)
    have hgate := (lemma3_1_gate D I J μ r hD hVne hμ hJ hr h2r hIsub hI x hx hxmax).1
    obtain ⟨W, hWI, hxW⟩ := hcov.2 x
    let B := I \ starAt I x
    have hWB : W ∈ B := Finset.mem_sdiff.mpr ⟨hWI, fun h => hxW (Finset.mem_filter.mp h).2⟩
    have hWcard : W.card ≤ r := hJ.2.2.2 _ (Finset.mem_filter.mp (hIsub hWI)).2
    have hM_lbN := sum_M_ge_choose hD hμ hJ hx hWB hWcard hxW
    have hM_ubN := sum_M_le_star_sdiff hIsub hI x
    have hIxsub : starAt I x ⊆ starAt F x := Finset.filter_subset_filter _ hIsub
    have hIxle : (starAt I x).card ≤ (starAt F x).card := Finset.card_le_card hIxsub
    have hIcard : (I.card : ℝ) = ((starAt I x).card : ℝ) + (B.card : ℝ) := by
      have hnat : B.card + (starAt I x).card = I.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      have hR : (B.card : ℝ) + ((starAt I x).card : ℝ) = (I.card : ℝ) := by exact_mod_cast hnat
      linarith
    have hstar_le_Δ : ((starAt F x).card : ℝ) ≤ (Δ : ℝ) :=
      Nat.cast_le.mpr (Finset.le_sup (f := fun v => (starAt F v).card) hx)
    have hsum_le : ∑ j ∈ J, (Nat.choose (μ - r - 1) (j - 1) : ℝ) ≤
        ((Δ : ℝ) - (I.card : ℝ)) + (B.card : ℝ) := by
      have hN : ∑ j ∈ J, Nat.choose (μ - r - 1) (j - 1) ≤ (starAt F x).card - (starAt I x).card :=
        le_trans hM_lbN hM_ubN
      have hR : ∑ j ∈ J, (Nat.choose (μ - r - 1) (j - 1) : ℝ) ≤
          (((starAt F x).card - (starAt I x).card : ℕ) : ℝ) := by exact_mod_cast hN
      rw [Nat.cast_sub hIxle] at hR
      linarith
    have hdef_ge : κ * (B.card : ℝ) ≤ (Δ : ℝ) - (I.card : ℝ) := by linarith
    refine ⟨hκpos, ?_⟩
    rw [ge_iff_le, div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + κ)]
    nlinarith
  refine ⟨hpart1, ?_, ?_⟩
  · intro V _ D I J μ r c hD hVne hμ hJ hr hc hμc hIsub hI hcov F Δ
    have hμcStar : cStar * (r : ℝ) ≤ (μ : ℝ) := by
      have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      nlinarith
    obtain ⟨hκpos, hbound⟩ := hpart1 D I J μ r hD hVne hμ hJ hr hμcStar hIsub hI hcov
    have hdisc := lemma3_2_discount J μ r c hJ hr (le_of_lt hc) hμc
    have hklt : kCoeff c < finiteGateCoeff J μ r := hdisc.2.2
    have hkpos : 0 < kCoeff c := kCoeff_pos hc
    have hmono : kCoeff c / (1 + kCoeff c) ≤ finiteGateCoeff J μ r / (1 + finiteGateCoeff J μ r) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hsum_nn : 0 ≤ ∑ j ∈ J, (Nat.choose (μ - r - 1) (j - 1) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    exact le_trans (mul_le_mul_of_nonneg_right hmono hsum_nn) hbound
  · rw [kCoeff_seven_halves]; norm_num

end HereditaryEKR.MainResults

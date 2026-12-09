module

public import HereditaryEKR.SpecGate
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Section 4.1: Local Obstruction and Simplex Disjointness Ratio (Proposition 4.1)

Formalizes Proposition 4.1:
1. For every real `c > 2`, an explicit petal complex `D_r` with exact minimum
   facet size `μ = ⌈cr⌉`, intersecting `r`-uniform family `I_r ⊆ D_r^r`, and
   vertex `x_r` of uniquely maximum degree in `I_r` (for large `r`) such that
   `|I_r \ (I_r)_{x_r}| > |(D_r^r)_{x_r} \ (I_r)_{x_r}|` while
   `|I_r \ (I_r)_{x_r}| / |(D_r^r)_{x_r}| → 0` as `r → ∞`.
2. In a single `μ`-point simplex, the fraction of the `x`-star at level `r`
   disjoint from a specified `r`-set `W` avoiding `x` is
   `C(μ - r - 1, r - 1) / C(μ - 1, r - 1)`.
-/

namespace HereditaryEKR.LocalObstruction

open scoped BigOperators
open Filter Topology
open HereditaryEKR.SpecGate

/-! ## Elementary combinatorial and asymptotic bounds -/

lemma choose_ratio_le_pow (n a : ℕ) :
    ∀ k : ℕ, a + k ≤ n → 1 ≤ n →
      (Nat.choose (n - a) k : ℝ) / (Nat.choose n k : ℝ) ≤
        (((n - a : ℕ) : ℝ) / (n : ℝ)) ^ k := by
  intro k
  induction k with
  | zero =>
    intro _ _; simp
  | succ k ih =>
    intro hle hn
    have hck_pos : (0 : ℝ) < (Nat.choose n k : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hck1_pos : (0 : ℝ) < (Nat.choose n (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h1 : (Nat.choose (n - a) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (Nat.choose (n - a) k : ℝ) * ((n - a - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq (n - a) k
    have h2 : (Nat.choose n (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (Nat.choose n k : ℝ) * ((n - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n k
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep_eq : (Nat.choose (n - a) (k + 1) : ℝ) / (Nat.choose n (k + 1) : ℝ) =
        (((n - a - k : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) *
          ((Nat.choose (n - a) k : ℝ) / (Nat.choose n k : ℝ)) := by
      field_simp [ne_of_gt hck1_pos, ne_of_gt hck_pos, ne_of_gt hnk_pos]
      have hmul : (Nat.choose (n - a) (k + 1) : ℝ) * (Nat.choose n k : ℝ) * ((n - k : ℕ) : ℝ) *
          ((k + 1 : ℕ) : ℝ) =
          (Nat.choose (n - a) k : ℝ) * ((n - a - k : ℕ) : ℝ) * (Nat.choose n (k + 1) : ℝ) *
          ((k + 1 : ℕ) : ℝ) := by
        calc
          (Nat.choose (n - a) (k + 1) : ℝ) * (Nat.choose n k : ℝ) * ((n - k : ℕ) : ℝ) *
              ((k + 1 : ℕ) : ℝ)
            = ((Nat.choose (n - a) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
                ((Nat.choose n k : ℝ) * ((n - k : ℕ) : ℝ)) := by ring
          _ = ((Nat.choose (n - a) k : ℝ) * ((n - a - k : ℕ) : ℝ)) *
                ((Nat.choose n (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by rw [h1, h2]
          _ = (Nat.choose (n - a) k : ℝ) * ((n - a - k : ℕ) : ℝ) *
                (Nat.choose n (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by ring
      exact mul_right_cancel₀ hk1_ne (by linarith)
    have hfrac_le : ((n - a - k : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) ≤
        ((n - a : ℕ) : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hnk_pos (Nat.cast_pos.mpr (by omega))]
      have hnat : (n - a - k) * n ≤ (n - a) * (n - k) := by
        have h1' : (n - a - k) * n + a * k = (n - a) * (n - k) := by
          zify [show a ≤ n by omega, show k ≤ n by omega, show a + k ≤ n by omega,
            show k ≤ n - a by omega]
          ring
        omega
      exact_mod_cast hnat
    have hih := ih (by omega) hn
    rw [hstep_eq, pow_succ']
    exact mul_le_mul hfrac_le hih
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

lemma two_pow_le_central_choose : ∀ n : ℕ, 2 ^ n ≤ Nat.choose (2 * n) n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : Nat.choose (2 * (n + 1)) (n + 1) =
        Nat.choose (2 * n + 1) n + Nat.choose (2 * n + 1) (n + 1) := by
      have : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [this, Nat.choose_succ_succ]
    have hsym : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := by
      have := Nat.choose_symm (n := 2 * n + 1) (k := n) (by omega)
      have hsub : 2 * n + 1 - n = n + 1 := by omega
      rwa [hsub] at this
    have hmono : Nat.choose (2 * n) n ≤ Nat.choose (2 * n + 1) n :=
      Nat.choose_le_choose n (by omega)
    rw [h1, hsym, pow_succ']
    omega

lemma nat_le_two_mul_three_halves_pow : ∀ n : ℕ, (n : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ n := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hpow_ge : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ']
    linarith

lemma tendsto_petal_bound {c : ℝ} (hc : 2 < c) :
    Tendsto (fun r : ℕ =>
      (1 - 1 / (2 * c)) ^ (r - 1) + ((c - 1) * (r : ℝ) + 2) / (2 : ℝ) ^ (r - 1))
      atTop (𝓝 0) := by
  have hq1_nn : 0 ≤ 1 - 1 / (2 * c) := by
    have : 1 / (2 * c) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hq1_lt : 1 - 1 / (2 * c) < 1 := by
    have : 0 < 1 / (2 * c) := div_pos one_pos (by linarith)
    linarith
  have ht1 : Tendsto (fun r : ℕ => (1 - 1 / (2 * c)) ^ (r - 1)) atTop (𝓝 0) := by
    have hbase := tendsto_pow_atTop_nhds_zero_of_lt_one hq1_nn hq1_lt
    exact hbase.comp (tendsto_sub_atTop_nat 1)
  have ht34 : Tendsto (fun r : ℕ => (3 / 4 : ℝ) ^ r) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht2 : Tendsto (fun r : ℕ => ((c - 1) * (r : ℝ) + 2) / (2 : ℝ) ^ (r - 1)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun r : ℕ => (4 * (c - 1) + 4) * (3 / 4 : ℝ) ^ r) atTop (𝓝 0) := by
      simpa using ht34.const_mul (4 * (c - 1) + 4)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with r _
      have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      exact div_nonneg (by nlinarith) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with r hr
      have hpow2 : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      have h1 : ((c - 1) * (r : ℝ) + 2) / (2 : ℝ) ^ (r - 1) =
          (2 * (c - 1) * (r : ℝ) + 4) / (2 : ℝ) ^ r := by
        have h2ne : (2 : ℝ) ^ (r - 1) ≠ 0 := by positivity
        rw [hpow2]
        field_simp [h2ne]
        ring
      rw [h1]
      have hr_le : (r : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ r := nat_le_two_mul_three_halves_pow r
      have h1_le : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      have h34 : (3 / 4 : ℝ) ^ r = (3 / 2 : ℝ) ^ r / (2 : ℝ) ^ r := by
        rw [← div_pow]; norm_num
      rw [h34, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)]
      nlinarith
  simpa using ht1.add ht2

/-! ## Concrete petal complex construction on `Fin (μ + m * p)` -/

section PetalConstruction

variable (μ r : ℕ)

/-- Number of vertices in each private petal `P_i` (`p = μ - r + 1`). -/
def petalP : ℕ := μ - r + 1

/-- Star size at `x` (`d = C(μ - 1, r - 1)`). -/
def petalD : ℕ := Nat.choose (μ - 1) (r - 1)

/-- Number of holes at `x` (`M = C(μ - r, r - 1)`). -/
def petalM : ℕ := Nat.choose (μ - r) (r - 1)

/-- Number of petals (`m = ⌊M / p⌋ + 1`). -/
def petalCount : ℕ := petalM μ r / petalP μ r + 1

/-- Ground set size `N = μ + m * p`. -/
def petalN : ℕ := μ + petalCount μ r * petalP μ r

/-- Base facet `F₀ = {0, ..., μ - 1}`. -/
def baseFacet : Finset (Fin (petalN μ r)) :=
  Finset.univ.filter (fun v => v.val < μ)

/-- Shared `(r - 1)`-set `R = {1, ..., r - 1}`. -/
def sharedR : Finset (Fin (petalN μ r)) :=
  Finset.univ.filter (fun v => 1 ≤ v.val ∧ v.val < r)

/-- Complement `Q = {r, ..., μ - 1}` inside `F₀ \ ({x} ∪ R)`. -/
def baseQ : Finset (Fin (petalN μ r)) :=
  Finset.univ.filter (fun v => r ≤ v.val ∧ v.val < μ)

/-- Private vertices `P_i` of the `i`-th petal (`0 ≤ i < m`). -/
def petalPrivate (i : Fin (petalCount μ r)) : Finset (Fin (petalN μ r)) :=
  Finset.univ.filter (fun v =>
    μ + i.val * petalP μ r ≤ v.val ∧ v.val < μ + (i.val + 1) * petalP μ r)

/-- The `i`-th petal facet `R ∪ P_i`. -/
def petalFacet (i : Fin (petalCount μ r)) : Finset (Fin (petalN μ r)) :=
  sharedR μ r ∪ petalPrivate μ r i

/-- The petal hereditary complex `D = powerset F₀ ∪ ⋃_i powerset (R ∪ P_i)`. -/
def petalComplex : Finset (Finset (Fin (petalN μ r))) :=
  (baseFacet μ r).powerset ∪
    Finset.univ.biUnion (fun i : Fin (petalCount μ r) => (petalFacet μ r i).powerset)

/-- The competing `r`-uniform intersecting family `I`:
all `r`-subsets of `F₀` through `0` meeting `R`, plus `R ∪ {y}` for every private `y ≥ μ`. -/
def petalFamily (hμ : 1 ≤ μ) : Finset (Finset (Fin (petalN μ r))) :=
  let x : Fin (petalN μ r) := ⟨0, by unfold petalN; omega⟩
  ((baseFacet μ r).powersetCard r).filter (fun A => x ∈ A ∧ (A ∩ sharedR μ r).Nonempty) ∪
    (Finset.univ.filter (fun y : Fin (petalN μ r) => μ ≤ y.val)).image
      (fun y => insert y (sharedR μ r))

lemma card_filter_lt_fin (N a : ℕ) (ha : a ≤ N) :
    (Finset.univ.filter (fun v : Fin N => v.val < a)).card = a := by
  have hbij : (Finset.univ.filter (fun v : Fin N => v.val < a)).card = (Finset.range a).card := by
    refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
    · intro v hv; exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ heq; exact Fin.ext heq
    · intro k hk
      have hka := Finset.mem_range.mp hk
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hka⟩, rfl⟩
  rw [hbij, Finset.card_range]

lemma card_filter_Ico_fin (N a b : ℕ) (_hab : a ≤ b) (hb : b ≤ N) :
    (Finset.univ.filter (fun v : Fin N => a ≤ v.val ∧ v.val < b)).card = b - a := by
  have hbij : (Finset.univ.filter (fun v : Fin N => a ≤ v.val ∧ v.val < b)).card =
      (Finset.Ico a b).card := by
    refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
    · intro v hv
      have h := (Finset.mem_filter.mp hv).2
      exact Finset.mem_Ico.mpr h
    · intro v₁ _ v₂ _ heq; exact Fin.ext heq
    · intro k hk
      have h := Finset.mem_Ico.mp hk
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

lemma petal_properties {μ r : ℕ} (hr : 2 ≤ r) (hμ : 2 * r ≤ μ) :
    let x : Fin (petalN μ r) := ⟨0, by unfold petalN; omega⟩
    let D := petalComplex μ r
    let I := petalFamily μ r (by omega)
    IsHereditary D ∧
    MinFacetEq D μ ∧
    I ⊆ level D r ∧
    IsIntersecting I ∧
    x ∈ support D ∧
    (starAt (level D r) x).card = petalD μ r ∧
    (starAt (level D r) x \ starAt I x).card = petalM μ r ∧
    (I \ starAt I x).card = petalCount μ r * petalP μ r ∧
    (starAt I x).card = petalD μ r - petalM μ r ∧
    ∀ y : Fin (petalN μ r), y ≠ x →
      (starAt I y).card ≤ Nat.choose (μ - 2) (r - 2) + petalCount μ r * petalP μ r := by
  intro x D I
  have hbase_card : (baseFacet μ r).card = μ :=
    card_filter_lt_fin (petalN μ r) μ (by unfold petalN; omega)
  have hR_card : (sharedR μ r).card = r - 1 :=
    card_filter_Ico_fin (petalN μ r) 1 r (by omega) (by unfold petalN; omega)
  have hQ_card : (baseQ μ r).card = μ - r :=
    card_filter_Ico_fin (petalN μ r) r μ (by omega) (by unfold petalN; omega)
  have hPi_card : ∀ i : Fin (petalCount μ r), (petalPrivate μ r i).card = petalP μ r := by
    intro i
    have hle : μ + (i.val + 1) * petalP μ r ≤ petalN μ r := by
      unfold petalN
      have : (i.val + 1) * petalP μ r ≤ petalCount μ r * petalP μ r :=
        Nat.mul_le_mul_right _ i.isLt
      omega
    have := card_filter_Ico_fin (petalN μ r) (μ + i.val * petalP μ r)
      (μ + (i.val + 1) * petalP μ r) (by nlinarith) hle
    have hsub : μ + (i.val + 1) * petalP μ r - (μ + i.val * petalP μ r) = petalP μ r := by
      have : (i.val + 1) * petalP μ r = i.val * petalP μ r + petalP μ r := by ring
      omega
    rwa [hsub] at this
  have hFi_card : ∀ i : Fin (petalCount μ r), (petalFacet μ r i).card = μ := by
    intro i
    have hdisj : Disjoint (sharedR μ r) (petalPrivate μ r i) := by
      rw [Finset.disjoint_left]
      intro v hvR hvP
      have h1 := (Finset.mem_filter.mp hvR).2
      have h2 := (Finset.mem_filter.mp hvP).2
      omega
    rw [petalFacet, Finset.card_union_of_disjoint hdisj, hR_card, hPi_card i, petalP]
    omega
  have hDher : IsHereditary D := by
    intro A B hBD hAB
    rcases Finset.mem_union.mp hBD with hB0 | hBi
    · exact Finset.mem_union_left _
        (Finset.mem_powerset.mpr (Finset.Subset.trans hAB (Finset.mem_powerset.mp hB0)))
    · obtain ⟨i, _, hBi'⟩ := Finset.mem_biUnion.mp hBi
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_powerset.mpr (Finset.Subset.trans hAB (Finset.mem_powerset.mp hBi'))⟩)
  have hMinFacet : MinFacetEq D μ := by
    refine ⟨?_, baseFacet μ r, ?_, hbase_card⟩
    · intro F ⟨hFD, hmax⟩
      rcases Finset.mem_union.mp hFD with hF0 | hFi
      · have heq := hmax (baseFacet μ r)
          (Finset.mem_union_left _ (Finset.mem_powerset.mpr (Finset.Subset.refl _)))
          (Finset.mem_powerset.mp hF0)
        rw [← heq, hbase_card]
      · obtain ⟨i, _, hFi'⟩ := Finset.mem_biUnion.mp hFi
        have heq := hmax (petalFacet μ r i)
          (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
              Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩))
          (Finset.mem_powerset.mp hFi')
        rw [← heq, hFi_card i]
    · refine ⟨Finset.mem_union_left _ (Finset.mem_powerset.mpr (Finset.Subset.refl _)),
        fun A hAD hsub => ?_⟩
      have hAcard : A.card ≤ μ := by
        rcases Finset.mem_union.mp hAD with hA0 | hAi
        · calc A.card ≤ (baseFacet μ r).card := Finset.card_le_card (Finset.mem_powerset.mp hA0)
            _ = μ := hbase_card
        · obtain ⟨i, _, hAi'⟩ := Finset.mem_biUnion.mp hAi
          calc A.card ≤ (petalFacet μ r i).card := Finset.card_le_card (Finset.mem_powerset.mp hAi')
            _ = μ := hFi_card i
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  let privAll : Finset (Fin (petalN μ r)) := Finset.univ.filter (fun y => μ ≤ y.val)
  have hpriv_card : privAll.card = petalCount μ r * petalP μ r := by
    have := card_filter_Ico_fin (petalN μ r) μ (petalN μ r) (by unfold petalN; omega) (le_refl _)
    have heq : privAll = Finset.univ.filter (fun v : Fin (petalN μ r) => μ ≤ v.val ∧ v.val < petalN μ r) := by
      ext v; simp [privAll]
    rw [heq, this]
    unfold petalN; omega
  have hpriv_in_petal : ∀ y ∈ privAll, ∃ i : Fin (petalCount μ r), y ∈ petalPrivate μ r i := by
    intro y hy
    have hμy : μ ≤ y.val := (Finset.mem_filter.mp hy).2
    have hp_pos : 0 < petalP μ r := by unfold petalP; omega
    let q := (y.val - μ) / petalP μ r
    have hq_lt : q < petalCount μ r := by
      rw [Nat.div_lt_iff_lt_mul hp_pos]
      have hy_lt : y.val < μ + petalCount μ r * petalP μ r := y.isLt
      omega
    refine ⟨⟨q, hq_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_, ?_⟩⟩
    · dsimp only [q]
      have h1 := Nat.div_mul_le_self (y.val - μ) (petalP μ r)
      omega
    · dsimp only [q]
      have h2 := Nat.lt_div_mul_add (a := y.val - μ) hp_pos
      have : ((y.val - μ) / petalP μ r + 1) * petalP μ r =
          (y.val - μ) / petalP μ r * petalP μ r + petalP μ r := by ring
      omega
  let I1 := ((baseFacet μ r).powersetCard r).filter (fun A => x ∈ A ∧ (A ∩ sharedR μ r).Nonempty)
  let I2 := privAll.image (fun y => insert y (sharedR μ r))
  have hI_eq : I = I1 ∪ I2 := rfl
  have hI1_sub : I1 ⊆ level D r := by
    intro A hA
    have hAp := (Finset.mem_filter.mp hA).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _
      (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hAp).1),
      (Finset.mem_powersetCard.mp hAp).2⟩
  have hI2_sub : I2 ⊆ level D r := by
    intro A hA
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨i, hyi⟩ := hpriv_in_petal y hy
    have hyR : y ∉ sharedR μ r := by
      intro hmem
      have h1 := (Finset.mem_filter.mp hmem).2
      have h2 := (Finset.mem_filter.mp hy).2
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_powerset.mpr ?_⟩), ?_⟩
    · exact Finset.insert_subset (Finset.mem_union_right _ hyi) Finset.subset_union_left
    · rw [Finset.card_insert_of_notMem hyR, hR_card]; omega
  have hIsub : I ⊆ level D r := Finset.union_subset hI1_sub hI2_sub
  have hIint : IsIntersecting I := by
    intro A hA B hB
    rcases Finset.mem_union.mp hA with hA1 | hA2 <;>
    rcases Finset.mem_union.mp hB with hB1 | hB2
    · exact ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hA1).2.1, (Finset.mem_filter.mp hB1).2.1⟩⟩
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hB2
      obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hA1).2.2
      exact ⟨z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
        Finset.mem_insert_of_mem (Finset.mem_inter.mp hz).2⟩⟩
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hA2
      obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hB1).2.2
      exact ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hz).2,
        (Finset.mem_inter.mp hz).1⟩⟩
    · obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp hA2
      obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp hB2
      have hRne : (sharedR μ r).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨z, hz⟩ := hRne
      exact ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hz, Finset.mem_insert_of_mem hz⟩⟩
  have hxF0 : x ∈ baseFacet μ r := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by dsimp [x]; omega⟩
  have hx_supp : x ∈ support D :=
    Finset.mem_biUnion.mpr ⟨baseFacet μ r,
      Finset.mem_union_left _ (Finset.mem_powerset.mpr (Finset.Subset.refl _)), hxF0⟩
  -- Identify `starAt (level D r) x` with `{A ∈ (baseFacet μ r).powersetCard r | x ∈ A}`
  have hx_not_petal : ∀ i : Fin (petalCount μ r), x ∉ petalFacet μ r i := by
    intro i hmem
    rcases Finset.mem_union.mp hmem with hR | hP
    · have := (Finset.mem_filter.mp hR).2; dsimp [x] at this; omega
    · have := (Finset.mem_filter.mp hP).2; dsimp [x] at this; omega
  have hstarD_eq : starAt (level D r) x =
      ((baseFacet μ r).powersetCard r).filter (fun A => x ∈ A) := by
    ext A
    simp only [starAt, level, D, petalComplex, Finset.mem_filter, Finset.mem_union,
      Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hA0 | ⟨i, hAi⟩, hAc⟩, hxA⟩
      · exact ⟨⟨hA0, hAc⟩, hxA⟩
      · exact False.elim (hx_not_petal i (hAi hxA))
    · rintro ⟨⟨hA0, hAc⟩, hxA⟩
      exact ⟨⟨Or.inl hA0, hAc⟩, hxA⟩
  have hstarD_card : (starAt (level D r) x).card = petalD μ r := by
    rw [hstarD_eq]
    have hbij : ((baseFacet μ r).powersetCard r).filter (fun A => x ∈ A) =
        (((baseFacet μ r).erase x).powersetCard (r - 1)).image (insert x) := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
      constructor
      · rintro ⟨⟨hsub, hcard⟩, hxA⟩
        refine ⟨A.erase x, ⟨?_, ?_⟩, Finset.insert_erase hxA⟩
        · intro y hy; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, hsub (Finset.mem_erase.mp hy).2⟩
        · rw [Finset.card_erase_of_mem hxA, hcard]
      · rintro ⟨S, ⟨hsub, hcard⟩, rfl⟩
        have hxS : x ∉ S := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
        refine ⟨⟨Finset.insert_subset hxF0 (fun y hy => (Finset.mem_erase.mp (hsub hy)).2), ?_⟩,
          Finset.mem_insert_self x S⟩
        rw [Finset.card_insert_of_notMem hxS, hcard]; omega
    have hinj : Set.InjOn (insert x)
        ((((baseFacet μ r).erase x).powersetCard (r - 1)) : Set (Finset (Fin (petalN μ r)))) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have h1 : x ∉ S₁ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS₁).1 h)).1 rfl
      have h2 : x ∉ S₂ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS₂).1 h)).1 rfl
      ext y
      by_cases hy : y = x
      · subst hy; exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
      · have := congrArg (fun s => y ∈ s) heq
        simpa [Finset.mem_insert, hy] using this
    rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_powersetCard,
      Finset.card_erase_of_mem hxF0, hbase_card, petalD]
  -- `starAt I x = I1` and `I \ starAt I x = I2`
  have hI2_no_x : ∀ A ∈ I2, x ∉ A := by
    intro A hA hxA
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hA
    rcases Finset.mem_insert.mp hxA with rfl | hxR
    · have := (Finset.mem_filter.mp hy).2; dsimp [x] at this; omega
    · have := (Finset.mem_filter.mp hxR).2; dsimp [x] at this; omega
  have hstarIx_eq : starAt I x = I1 := by
    ext A
    simp only [starAt, hI_eq, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hA1 | hA2, hxA⟩
      · exact hA1
      · exact False.elim (hI2_no_x A hA2 hxA)
    · intro hA1
      exact ⟨Or.inl hA1, (Finset.mem_filter.mp hA1).2.1⟩
  have hoff_eq : I \ starAt I x = I2 := by
    rw [hstarIx_eq, hI_eq]
    ext A
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hA1 | hA2, hnot1⟩
      · exact False.elim (hnot1 hA1)
      · exact hA2
    · intro hA2
      exact ⟨Or.inr hA2, fun hA1 => hI2_no_x A hA2 (Finset.mem_filter.mp hA1).2.1⟩
  have hoff_card : (I \ starAt I x).card = petalCount μ r * petalP μ r := by
    rw [hoff_eq]
    have hinj : Set.InjOn (fun y => insert y (sharedR μ r)) (privAll : Set (Fin (petalN μ r))) := by
      intro y₁ hy₁ y₂ hy₂ heq
      dsimp only at heq
      have hy₁R : y₁ ∉ sharedR μ r := by
        intro h; have := (Finset.mem_filter.mp h).2; have := (Finset.mem_filter.mp hy₁).2; omega
      have hmem : y₁ ∈ insert y₂ (sharedR μ r) := by rw [← heq]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hmem with rfl | h
      · rfl
      · exact False.elim (hy₁R h)
    rw [Finset.card_image_of_injOn hinj, hpriv_card]
  have hholes_eq : starAt (level D r) x \ starAt I x =
      ((baseQ μ r).powersetCard (r - 1)).image (insert x) := by
    rw [hstarD_eq, hstarIx_eq]
    ext A
    simp only [I1, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨hAF0, hAc⟩, hxA⟩, hnot⟩
      have hdisjR : Disjoint A (sharedR μ r) := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        by_contra hne
        exact hnot ⟨⟨hAF0, hAc⟩, hxA, Finset.nonempty_iff_ne_empty.mpr hne⟩
      refine ⟨A.erase x, ⟨?_, ?_⟩, Finset.insert_erase hxA⟩
      · intro v hv
        have hvne : v ≠ x := (Finset.mem_erase.mp hv).1
        have hvA : v ∈ A := (Finset.mem_erase.mp hv).2
        have hvlt : v.val < μ := (Finset.mem_filter.mp (hAF0 hvA)).2
        have hv1 : 1 ≤ v.val := by
          by_contra h0
          have : v = x := Fin.ext (by dsimp [x]; omega)
          exact hvne this
        have hvr : r ≤ v.val := by
          by_contra hlt
          have hvR : v ∈ sharedR μ r := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv1, by omega⟩
          exact Finset.disjoint_left.mp hdisjR hvA hvR
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvr, hvlt⟩
      · rw [Finset.card_erase_of_mem hxA, hAc]
    · rintro ⟨S, ⟨hSQ, hSc⟩, rfl⟩
      have hxS : x ∉ S := by
        intro hxS; have := (Finset.mem_filter.mp (hSQ hxS)).2; dsimp [x] at this; omega
      have hSF0 : S ⊆ baseFacet μ r := fun v hv =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp (hSQ hv)).2.2⟩
      refine ⟨⟨⟨Finset.insert_subset hxF0 hSF0, by rw [Finset.card_insert_of_notMem hxS, hSc]; omega⟩,
        Finset.mem_insert_self x S⟩, ?_⟩
      rintro ⟨_, _, ⟨v, hv⟩⟩
      have hv1 := (Finset.mem_inter.mp hv).1
      have hvR := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
      rcases Finset.mem_insert.mp hv1 with rfl | hvS
      · dsimp [x] at hvR; omega
      · have := (Finset.mem_filter.mp (hSQ hvS)).2; omega
  have hholes_card : (starAt (level D r) x \ starAt I x).card = petalM μ r := by
    rw [hholes_eq]
    have hinj : Set.InjOn (insert x) (((baseQ μ r).powersetCard (r - 1)) : Set (Finset (Fin (petalN μ r)))) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have h1 : x ∉ S₁ := by
        intro h; have := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hS₁).1 h)).2
        dsimp [x] at this; omega
      have h2 : x ∉ S₂ := by
        intro h; have := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hS₂).1 h)).2
        dsimp [x] at this; omega
      ext v
      by_cases hv : v = x
      · subst hv; exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
      · have := congrArg (fun s => v ∈ s) heq
        simpa [Finset.mem_insert, hv] using this
    rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, hQ_card, petalM]
  have hIx_card : (starAt I x).card = petalD μ r - petalM μ r := by
    have hsub : starAt I x ⊆ starAt (level D r) x := Finset.filter_subset_filter _ hIsub
    have hadd := Finset.card_sdiff_add_card_eq_card hsub
    omega
  -- Upper bound on `(starAt I y).card` for every `y ≠ x`
  have hdeg_y : ∀ y : Fin (petalN μ r), y ≠ x →
      (starAt I y).card ≤ Nat.choose (μ - 2) (r - 2) + petalCount μ r * petalP μ r := by
    intro y hyx
    have hsplit : starAt I y = starAt I1 y ∪ starAt I2 y := by
      ext A; simp [starAt, hI_eq]; tauto
    have hcard_le : (starAt I y).card ≤ (starAt I1 y).card + (starAt I2 y).card := by
      rw [hsplit]; exact Finset.card_union_le _ _
    have hI2y : (starAt I2 y).card ≤ petalCount μ r * petalP μ r := by
      rw [← hoff_card, hoff_eq]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have hI1y : (starAt I1 y).card ≤ Nat.choose (μ - 2) (r - 2) := by
      by_cases hyF0 : y ∈ baseFacet μ r
      · have hsub : starAt I1 y ⊆
            ((((baseFacet μ r).erase x).erase y).powersetCard (r - 2)).image
              (fun S => insert x (insert y S)) := by
          intro A hA
          have hA1 := (Finset.mem_filter.mp hA).1
          have hyA : y ∈ A := (Finset.mem_filter.mp hA).2
          have hAp := (Finset.mem_filter.mp hA1).1
          have hAF0 : A ⊆ baseFacet μ r := (Finset.mem_powersetCard.mp hAp).1
          have hAc : A.card = r := (Finset.mem_powersetCard.mp hAp).2
          have hxA : x ∈ A := (Finset.mem_filter.mp hA1).2.1
          let S := (A.erase x).erase y
          have hyAx : y ∈ A.erase x := Finset.mem_erase.mpr ⟨hyx, hyA⟩
          refine Finset.mem_image.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
          · intro v hv
            have hvy := (Finset.mem_erase.mp hv).1
            have hvx := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
            have hvA := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
            exact Finset.mem_erase.mpr ⟨hvy, Finset.mem_erase.mpr ⟨hvx, hAF0 hvA⟩⟩
          · dsimp only [S]
            rw [Finset.card_erase_of_mem hyAx, Finset.card_erase_of_mem hxA, hAc]; omega
          · dsimp only [S]
            rw [Finset.insert_erase hyAx, Finset.insert_erase hxA]
        calc
          (starAt I1 y).card
            ≤ (((((baseFacet μ r).erase x).erase y).powersetCard (r - 2)).image
                (fun S => insert x (insert y S))).card := Finset.card_le_card hsub
          _ ≤ ((((baseFacet μ r).erase x).erase y).powersetCard (r - 2)).card := Finset.card_image_le
          _ = Nat.choose (((baseFacet μ r).erase x).erase y).card (r - 2) := Finset.card_powersetCard _ _
          _ = Nat.choose (μ - 2) (r - 2) := by
                have hyF0x : y ∈ (baseFacet μ r).erase x := Finset.mem_erase.mpr ⟨hyx, hyF0⟩
                rw [Finset.card_erase_of_mem hyF0x, Finset.card_erase_of_mem hxF0, hbase_card,
                  Nat.sub_sub]
      · have hempty : starAt I1 y = ∅ := by
          ext A; simp only [starAt, I1, Finset.mem_filter, Finset.mem_powersetCard,
            Finset.notMem_empty, iff_false]
          rintro ⟨⟨⟨hsub, _⟩, _⟩, hyA⟩
          exact hyF0 (hsub hyA)
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
    omega
  exact ⟨hDher, hMinFacet, hIsub, hIint, hx_supp, hstarD_card, hholes_card, hoff_card, hIx_card, hdeg_y⟩

end PetalConstruction

/-! ## Proof of Proposition 4.1 -/

/-- **Proposition 4.1**: Local obstruction sequence for every `c > 2` and simplex disjointness ratio. -/
theorem proposition4_1_localObstruction : Proposition4_1_LocalObstructionStmt := by
  refine ⟨?_, ?_⟩
  · -- Part 1: Petal local obstruction for every real `c > 2`
    intro c hc
    let μOf : ℕ → ℕ := fun r => Nat.ceil (c * (r : ℝ))
    let f : ℕ → ℝ := fun r =>
      if 2 ≤ r then ((petalCount (μOf r) r * petalP (μOf r) r : ℕ) : ℝ) / ((petalD (μOf r) r : ℕ) : ℝ)
      else 0
    have hμ_ge : ∀ r : ℕ, 2 ≤ r → 2 * r + 1 ≤ μOf r := by
      intro r hr
      have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hgt : ((2 * r : ℕ) : ℝ) < c * (r : ℝ) := by push_cast; nlinarith
      have hlt : 2 * r < μOf r := Nat.lt_ceil.mpr hgt
      omega
    have hμ_lt : ∀ r : ℕ, 2 ≤ r → ((μOf r : ℝ) - 1) < c * (r : ℝ) := by
      intro r hr
      have hnn : 0 ≤ c * (r : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg r)
      have hlt := Nat.ceil_lt_add_one hnn
      dsimp only [μOf]; linarith
    have hf_le_bound : ∀ r : ℕ, 2 ≤ r →
        0 ≤ f r ∧
        f r ≤ (1 - 1 / (2 * c)) ^ (r - 1) + ((c - 1) * (r : ℝ) + 2) / (2 : ℝ) ^ (r - 1) := by
      intro r hr
      let μ := μOf r
      have hμ2r : 2 * r + 1 ≤ μ := hμ_ge r hr
      have hμlt : (μ : ℝ) - 1 < c * (r : ℝ) := hμ_lt r hr
      have hd_pos : (0 : ℝ) < (petalD μ r : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hp_pos : 0 < petalP μ r := by unfold petalP; omega
      have hmp_le : petalCount μ r * petalP μ r ≤ petalM μ r + petalP μ r := by
        unfold petalCount
        have h1 : (petalM μ r / petalP μ r + 1) * petalP μ r =
            (petalM μ r / petalP μ r) * petalP μ r + petalP μ r := by ring
        have h2 := Nat.div_mul_le_self (petalM μ r) (petalP μ r)
        omega
      have hf_eq : f r = ((petalCount μ r * petalP μ r : ℕ) : ℝ) / (petalD μ r : ℝ) := by
        simp [f, hr, μ]
      refine ⟨by rw [hf_eq]; exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hd_pos), ?_⟩
      rw [hf_eq]
      have hstep1 : ((petalCount μ r * petalP μ r : ℕ) : ℝ) / (petalD μ r : ℝ) ≤
          (petalM μ r : ℝ) / (petalD μ r : ℝ) + (petalP μ r : ℝ) / (petalD μ r : ℝ) := by
        rw [← add_div, div_le_div_iff_of_pos_right hd_pos]
        exact_mod_cast hmp_le
      -- Bound `M / d ≤ (1 - 1 / (2 * c)) ^ (r - 1)`
      have hMd : (petalM μ r : ℝ) / (petalD μ r : ℝ) ≤ (1 - 1 / (2 * c)) ^ (r - 1) := by
        have hcr := choose_ratio_le_pow (μ - 1) (r - 1) (r - 1) (by omega) (by omega)
        have hsub : μ - 1 - (r - 1) = μ - r := by omega
        rw [hsub] at hcr
        have hbase_le : ((μ - r : ℕ) : ℝ) / ((μ - 1 : ℕ) : ℝ) ≤ 1 - 1 / (2 * c) := by
          have h1 : ((μ - r : ℕ) : ℝ) = (μ : ℝ) - (r : ℝ) := Nat.cast_sub (show r ≤ μ by omega)
          have h2 : ((μ - 1 : ℕ) : ℝ) = (μ : ℝ) - 1 := by
            rw [Nat.cast_sub (show 1 ≤ μ by omega), Nat.cast_one]
          rw [h1, h2]
          have hμ1pos : (0 : ℝ) < (μ : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast (by omega : 2 ≤ μ)
            linarith
          have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          have hrew : ((μ : ℝ) - (r : ℝ)) / ((μ : ℝ) - 1) = 1 - ((r : ℝ) - 1) / ((μ : ℝ) - 1) := by
            field_simp [ne_of_gt hμ1pos]; ring
          rw [hrew]
          have hfrac : 1 / (2 * c) ≤ ((r : ℝ) - 1) / ((μ : ℝ) - 1) := by
            rw [div_le_div_iff₀ (by linarith) hμ1pos]
            nlinarith
          linarith
        have hbase_nn : 0 ≤ ((μ - r : ℕ) : ℝ) / ((μ - 1 : ℕ) : ℝ) :=
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        exact le_trans hcr (pow_le_pow_left₀ hbase_nn hbase_le (r - 1))
      -- Bound `p / d ≤ ((c - 1) * r + 2) / 2 ^ (r - 1)`
      have hpd : (petalP μ r : ℝ) / (petalD μ r : ℝ) ≤
          ((c - 1) * (r : ℝ) + 2) / (2 : ℝ) ^ (r - 1) := by
        have hd_lb : 2 ^ (r - 1) ≤ petalD μ r := by
          calc
            2 ^ (r - 1) ≤ Nat.choose (2 * (r - 1)) (r - 1) := two_pow_le_central_choose (r - 1)
            _ ≤ Nat.choose (μ - 1) (r - 1) := Nat.choose_le_choose (r - 1) (by omega)
        have hd_lbR : (2 : ℝ) ^ (r - 1) ≤ (petalD μ r : ℝ) := by exact_mod_cast hd_lb
        have hp_ub : (petalP μ r : ℝ) ≤ (c - 1) * (r : ℝ) + 2 := by
          unfold petalP
          rw [Nat.cast_add, Nat.cast_sub (by omega : r ≤ μ), Nat.cast_one]
          linarith
        calc
          (petalP μ r : ℝ) / (petalD μ r : ℝ)
            ≤ ((c - 1) * (r : ℝ) + 2) / (petalD μ r : ℝ) :=
                div_le_div_of_nonneg_right hp_ub (le_of_lt hd_pos)
          _ ≤ ((c - 1) * (r : ℝ) + 2) / (2 : ℝ) ^ (r - 1) :=
                div_le_div_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) r])
                  (by positivity) hd_lbR
      linarith
    have hf_tendsto : Tendsto f atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_petal_bound hc) ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with r hr
        exact (hf_le_bound r hr).1
      · filter_upwards [eventually_ge_atTop 2] with r hr
        exact (hf_le_bound r hr).2
    -- Choose `R₀ ≥ 2` such that for all `r ≥ R₀`, `f r < (1 - 1 / c) / 3`
    have hε_pos : 0 < (1 - 1 / c) / 3 := by
      have : 1 / c < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have hev : ∀ᶠ r in atTop, f r < (1 - 1 / c) / 3 := by
      have hmem : Set.Iio ((1 - 1 / c) / 3) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hε_pos
      exact hf_tendsto.eventually hmem
    rw [Filter.eventually_atTop] at hev
    obtain ⟨R₁, hR₁⟩ := hev
    refine ⟨f, hf_tendsto, max 2 R₁, fun r hr => ?_⟩
    have hr2 : 2 ≤ r := le_trans (le_max_left 2 R₁) hr
    have hrR1 : R₁ ≤ r := le_trans (le_max_right 2 R₁) hr
    let μ := μOf r
    have hμ2r : 2 * r + 1 ≤ μ := hμ_ge r hr2
    have hprops := petal_properties (μ := μ) (r := r) hr2 (by omega)
    let x : Fin (petalN μ r) := ⟨0, by unfold petalN; omega⟩
    let D := petalComplex μ r
    let I := petalFamily μ r (by omega)
    have hp_pos : 0 < petalP μ r := by unfold petalP; omega
    have hM_lt_mp : petalM μ r < petalCount μ r * petalP μ r := by
      unfold petalCount
      have h1 : (petalM μ r / petalP μ r + 1) * petalP μ r =
          (petalM μ r / petalP μ r) * petalP μ r + petalP μ r := by ring
      have h2 := Nat.lt_div_mul_add (a := petalM μ r) hp_pos
      omega
    have hd_pos : (0 : ℝ) < (petalD μ r : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hfr_eq : ((I \ starAt I x).card : ℝ) / ((starAt (level D r) x).card : ℝ) = f r := by
      rw [hprops.2.2.2.2.2.2.2.1, hprops.2.2.2.2.2.1]
      simp [f, hr2, μ]
    have hfr_lt : f r < (1 - 1 / c) / 3 := hR₁ r hrR1
    -- Show `x` has uniquely highest degree in `I`
    have hmax_deg : ∀ y : Fin (petalN μ r), y ≠ x → (starAt I y).card < (starAt I x).card := by
      intro y hyx
      have hdeg_le := hprops.2.2.2.2.2.2.2.2.2 y hyx
      have hIx_eq := hprops.2.2.2.2.2.2.2.2.1
      -- Check `C(μ - 2, r - 2) / d = (r - 1) / (μ - 1) < 1 / c`
      have hc2_eq : (Nat.choose (μ - 2) (r - 2) : ℝ) / (petalD μ r : ℝ) =
          ((r : ℝ) - 1) / ((μ : ℝ) - 1) := by
        have hnat : (r - 1) * Nat.choose (μ - 1) (r - 1) = (μ - 1) * Nat.choose (μ - 2) (r - 2) := by
          have hpas : Nat.choose (μ - 1) (r - 1) =
              Nat.choose (μ - 2) (r - 2) + Nat.choose (μ - 2) (r - 1) := by
            have h1 : μ - 1 = (μ - 2) + 1 := by omega
            have h2 : r - 1 = (r - 2) + 1 := by omega
            rw [h1, h2, Nat.choose_succ_succ]
          have habs := Nat.choose_succ_right_eq (μ - 2) (r - 2)
          have h2 : r - 2 + 1 = r - 1 := by omega
          rw [h2] at habs
          have h3 : (μ - 2 - (r - 2)) + (r - 1) = μ - 1 := by omega
          calc
            (r - 1) * Nat.choose (μ - 1) (r - 1)
              = (r - 1) * Nat.choose (μ - 2) (r - 2) +
                  Nat.choose (μ - 2) (r - 1) * (r - 1) := by rw [hpas]; ring
            _ = (r - 1) * Nat.choose (μ - 2) (r - 2) +
                  Nat.choose (μ - 2) (r - 2) * (μ - 2 - (r - 2)) := by rw [habs]
            _ = ((μ - 2 - (r - 2)) + (r - 1)) * Nat.choose (μ - 2) (r - 2) := by ring
            _ = (μ - 1) * Nat.choose (μ - 2) (r - 2) := by rw [h3]
        have hR : ((r - 1 : ℕ) : ℝ) * (petalD μ r : ℝ) =
            ((μ - 1 : ℕ) : ℝ) * (Nat.choose (μ - 2) (r - 2) : ℝ) := by
          unfold petalD; exact_mod_cast hnat
        rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 1 ≤ μ), Nat.cast_one] at hR
        have hμ1 : (0 : ℝ) < (μ : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast (by omega : 2 ≤ μ)
          linarith
        rw [div_eq_div_iff (ne_of_gt hd_pos) (ne_of_gt hμ1)]
        linarith
      have hratio_lt : ((r : ℝ) - 1) / ((μ : ℝ) - 1) < 1 / c := by
        have hμ1 : (0 : ℝ) < (μ : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast (by omega : 2 ≤ μ)
          linarith
        have hcr_le : c * (r : ℝ) ≤ (μ : ℝ) := Nat.le_ceil (c * (r : ℝ))
        rw [div_lt_div_iff₀ hμ1 (by linarith)]
        nlinarith
      have hM_le_d : petalM μ r ≤ petalD μ r :=
        Nat.choose_le_choose (r - 1) (by omega)
      have hM_div_lt : (petalM μ r : ℝ) / (petalD μ r : ℝ) < (1 - 1 / c) / 3 := by
        have h1 : (petalM μ r : ℝ) < ((petalCount μ r * petalP μ r : ℕ) : ℝ) := by
          exact_mod_cast hM_lt_mp
        have h2 : (petalM μ r : ℝ) / (petalD μ r : ℝ) < f r := by
          rw [← hfr_eq, hprops.2.2.2.2.2.2.2.1, hprops.2.2.2.2.2.1]
          exact div_lt_div_of_pos_right h1 hd_pos
        linarith
      have hstrictR : ((Nat.choose (μ - 2) (r - 2) + petalCount μ r * petalP μ r : ℕ) : ℝ) <
          ((petalD μ r - petalM μ r : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hM_le_d]
        have hdiv_lt : ((Nat.choose (μ - 2) (r - 2) : ℝ) +
            ((petalCount μ r * petalP μ r : ℕ) : ℝ)) / (petalD μ r : ℝ) <
            ((petalD μ r : ℝ) - (petalM μ r : ℝ)) / (petalD μ r : ℝ) := by
          rw [add_div, sub_div, div_self (ne_of_gt hd_pos), hc2_eq]
          have hfeq2 : ((petalCount μ r * petalP μ r : ℕ) : ℝ) / (petalD μ r : ℝ) = f r := by
            simp [f, hr2, μ]
          rw [hfeq2]
          linarith
        exact (div_lt_div_iff_of_pos_right hd_pos).mp hdiv_lt
      have hstrictN : Nat.choose (μ - 2) (r - 2) + petalCount μ r * petalP μ r <
          petalD μ r - petalM μ r := by exact_mod_cast hstrictR
      dsimp only [I, x] at hdeg_le hIx_eq ⊢
      omega
    refine ⟨petalN μ r, D, I, x, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1,
      hprops.2.2.2.2.1, hmax_deg, ?_, hfr_eq⟩
    rw [hprops.2.2.2.2.2.2.1, hprops.2.2.2.2.2.2.2.1]
    exact hM_lt_mp
  · -- Part 2: Exact simplex disjointness ratio `C(μ - r - 1, r - 1) / C(μ - 1, r - 1)`
    intro μ r x W hr hWcard hxW simplex xStar
    have hμ_ge : r + 1 ≤ μ := by
      have h1 : (insert x W).card = r + 1 := by rw [Finset.card_insert_of_notMem hxW, hWcard]
      have h2 : (insert x W).card ≤ (Finset.univ : Finset (Fin μ)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at h2
      omega
    have hxStar_card : xStar.card = Nat.choose (μ - 1) (r - 1) := by
      have hbij : xStar = (((Finset.univ : Finset (Fin μ)).erase x).powersetCard (r - 1)).image
          (insert x) := by
        ext A
        simp only [xStar, simplex, starAt, level, Finset.mem_filter, Finset.mem_powerset,
          Finset.subset_univ, true_and, Finset.mem_image, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hAc, hxA⟩
          refine ⟨A.erase x, ⟨?_, ?_⟩, Finset.insert_erase hxA⟩
          · intro y hy; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ y⟩
          · rw [Finset.card_erase_of_mem hxA, hAc]
        · rintro ⟨S, ⟨hsub, hSc⟩, rfl⟩
          have hxS : x ∉ S := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
          exact ⟨by rw [Finset.card_insert_of_notMem hxS, hSc]; omega, Finset.mem_insert_self x S⟩
      have hinj : Set.InjOn (insert x)
          ((((Finset.univ : Finset (Fin μ)).erase x).powersetCard (r - 1)) : Set (Finset (Fin μ))) := by
        intro S₁ hS₁ S₂ hS₂ heq
        have h1 : x ∉ S₁ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS₁).1 h)).1 rfl
        have h2 : x ∉ S₂ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS₂).1 h)).1 rfl
        ext y
        by_cases hy : y = x
        · subst hy; exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
        · have := congrArg (fun s => y ∈ s) heq
          simpa [Finset.mem_insert, hy] using this
      rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
    have hdisj_card : (xStar.filter (fun A => Disjoint A W)).card = Nat.choose (μ - r - 1) (r - 1) := by
      let avail := (Finset.univ : Finset (Fin μ)) \ insert x W
      have havail_card : avail.card = μ - r - 1 := by
        dsimp only [avail]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_insert_of_notMem hxW, hWcard]
        omega
      have hbij : xStar.filter (fun A => Disjoint A W) =
          (avail.powersetCard (r - 1)).image (insert x) := by
        ext A
        simp only [xStar, simplex, starAt, level, avail, Finset.mem_filter, Finset.mem_powerset,
          Finset.subset_univ, true_and, Finset.mem_image, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨hAc, hxA⟩, hdisj⟩
          refine ⟨A.erase x, ⟨?_, ?_⟩, Finset.insert_erase hxA⟩
          · intro y hy
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, ?_⟩
            intro hyxW
            rcases Finset.mem_insert.mp hyxW with rfl | hyW
            · exact (Finset.mem_erase.mp hy).1 rfl
            · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hy).2 hyW
          · rw [Finset.card_erase_of_mem hxA, hAc]
        · rintro ⟨S, ⟨hSsub, hSc⟩, rfl⟩
          have hxS : x ∉ S := fun h =>
            (Finset.mem_sdiff.mp (hSsub h)).2 (Finset.mem_insert_self x W)
          have hSW : Disjoint S W := by
            rw [Finset.disjoint_left]
            intro y hyS hyW
            exact (Finset.mem_sdiff.mp (hSsub hyS)).2 (Finset.mem_insert_of_mem hyW)
          exact ⟨⟨by rw [Finset.card_insert_of_notMem hxS, hSc]; omega, Finset.mem_insert_self x S⟩,
            Finset.disjoint_insert_left.mpr ⟨hxW, hSW⟩⟩
      have hinj : Set.InjOn (insert x) ((avail.powersetCard (r - 1)) : Set (Finset (Fin μ))) := by
        intro S₁ hS₁ S₂ hS₂ heq
        have h1 : x ∉ S₁ := fun h =>
          (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hS₁).1 h)).2 (Finset.mem_insert_self x W)
        have h2 : x ∉ S₂ := fun h =>
          (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hS₂).1 h)).2 (Finset.mem_insert_self x W)
        ext y
        by_cases hy : y = x
        · subst hy; exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
        · have := congrArg (fun s => y ∈ s) heq
          simpa [Finset.mem_insert, hy] using this
      rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_powersetCard, havail_card]
    rw [hxStar_card, hdisj_card]

end HereditaryEKR.LocalObstruction

module

public import HereditaryEKR.SpecGate
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Section 2: Walsh–Fourier Downset Trace Inequality (Lemma 2.1)

Proves the trace inequality of Ellis–Filmus–Friedgut (Lemma 2.1) in completely
self-contained elementary algebra over `Finset V → ℝ` (Walsh character
orthogonality, Gram–Schmidt + Bessel's inequality, and maximal intersecting
completion), plus reusable Walsh inversion/Parseval identities for Section 4.
-/

namespace HereditaryEKR.WalshTrace

open scoped BigOperators
open HereditaryEKR.SpecGate

universe u

/-! ## Elementary Walsh character algebra -/

lemma walshChar_comm {V : Type u} [DecidableEq V] (T A : Finset V) :
    walshChar T A = walshChar A T := by
  simp [walshChar, Finset.inter_comm]

lemma walshChar_empty_left {V : Type u} [DecidableEq V] (A : Finset V) :
    walshChar ∅ A = 1 := by
  simp [walshChar]

lemma walshChar_empty_right {V : Type u} [DecidableEq V] (T : Finset V) :
    walshChar T ∅ = 1 := by
  simp [walshChar]

lemma walshChar_sq {V : Type u} [DecidableEq V] (T A : Finset V) :
    (walshChar T A) ^ 2 = 1 := by
  simp [walshChar, ← pow_mul]

lemma card_symmDiff_add_two_inter {V : Type u} [DecidableEq V] (X Y : Finset V) :
    (symmDiff X Y).card + 2 * (X ∩ Y).card = X.card + Y.card := by
  have h1 : X ∪ Y = symmDiff X Y ∪ (X ∩ Y) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]
    tauto
  have hdisj : Disjoint (symmDiff X Y) (X ∩ Y) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_symmDiff] at ha1
    simp only [Finset.mem_inter] at ha2
    tauto
  have hcard1 : (X ∪ Y).card = (symmDiff X Y).card + (X ∩ Y).card := by
    rw [h1, Finset.card_union_of_disjoint hdisj]
  have hcard2 := Finset.card_union_add_card_inter X Y
  omega

lemma walshChar_symmDiff_right {V : Type u} [DecidableEq V] (C A B : Finset V) :
    walshChar C (symmDiff A B) = walshChar C A * walshChar C B := by
  unfold walshChar
  have hinter : C ∩ symmDiff A B = symmDiff (C ∩ A) (C ∩ B) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_symmDiff]
    tauto
  rw [hinter, ← pow_add]
  have hcard := card_symmDiff_add_two_inter (C ∩ A) (C ∩ B)
  rw [← hcard, pow_add, pow_mul]
  norm_num

lemma walshChar_symmDiff_left {V : Type u} [DecidableEq V] (C D A : Finset V) :
    walshChar (symmDiff C D) A = walshChar C A * walshChar D A := by
  rw [walshChar_comm, walshChar_symmDiff_right, walshChar_comm C A, walshChar_comm D A]

lemma walshChar_compl_right {V : Type u} [Fintype V] [DecidableEq V] (T A : Finset V) :
    walshChar T Aᶜ = (-1 : ℝ) ^ T.card * walshChar T A := by
  have hcompl : Aᶜ = symmDiff Finset.univ A := by
    ext x
    simp [Finset.mem_symmDiff]
  rw [hcompl, walshChar_symmDiff_right]
  simp [walshChar]

lemma walshChar_compl_left {V : Type u} [Fintype V] [DecidableEq V] (T A : Finset V) :
    walshChar Tᶜ A = walshChar Finset.univ A * walshChar T A := by
  rw [walshChar_comm, walshChar_compl_right]
  simp [walshChar, Finset.inter_comm]

lemma walshChar_insert_left {V : Type u} [DecidableEq V] {x : V} {T : Finset V}
    (hx : x ∉ T) (B : Finset V) :
    walshChar (insert x T) B = (if x ∈ B then (-1 : ℝ) else 1) * walshChar T B := by
  unfold walshChar
  by_cases hB : x ∈ B
  · have h1 : insert x T ∩ B = insert x (T ∩ B) := by
      ext y; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
      · rintro ⟨rfl | hy, hyB⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hy, hyB⟩
      · rintro (rfl | ⟨hy, hyB⟩)
        · exact ⟨Or.inl rfl, hB⟩
        · exact ⟨Or.inr hy, hyB⟩
    have hnot : x ∉ T ∩ B := fun h => hx (Finset.mem_inter.mp h).1
    rw [h1, Finset.card_insert_of_notMem hnot, pow_succ']
    simp [hB]
  · have h1 : insert x T ∩ B = T ∩ B := by
      ext y; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
      · rintro ⟨rfl | hy, hyB⟩
        · exact False.elim (hB hyB)
        · exact ⟨hy, hyB⟩
      · rintro ⟨hy, hyB⟩
        exact ⟨Or.inr hy, hyB⟩
    rw [h1]
    simp [hB]

/-- Fundamental powerset character sum:
`∑_{T ⊆ S} χ_T(B) = 2^{|S|}` if `S` and `B` are disjoint, and `0` otherwise. -/
lemma sum_walshChar_powerset {V : Type u} [DecidableEq V] (S B : Finset V) :
    ∑ T ∈ S.powerset, walshChar T B = if Disjoint S B then (2 : ℝ) ^ S.card else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    simp [walshChar]
  | @insert x S hx ih =>
    have hsplit : (insert x S).powerset = S.powerset ∪ S.powerset.image (insert x) :=
      Finset.powerset_insert S x
    have hdisj : Disjoint S.powerset (S.powerset.image (insert x)) := by
      rw [Finset.disjoint_left]
      intro A hA1 hA2
      rw [Finset.mem_image] at hA2
      obtain ⟨T, _, rfl⟩ := hA2
      exact hx (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self x T))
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
    have hsum_img :
        ∑ T ∈ S.powerset, walshChar (insert x T) B =
          (if x ∈ B then (-1 : ℝ) else 1) * ∑ T ∈ S.powerset, walshChar T B := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hxT : x ∉ T := fun h => hx (Finset.mem_powerset.mp hT h)
      exact walshChar_insert_left hxT B
    rw [hsum_img, ih, Finset.card_insert_of_notMem hx]
    by_cases hxB : x ∈ B
    · have hnd : ¬ Disjoint (insert x S) B := by
        intro h
        exact Finset.disjoint_left.mp h (Finset.mem_insert_self x S) hxB
      simp only [hxB, hnd, ite_true, ite_false]
      split_ifs <;> ring
    · have hd : Disjoint (insert x S) B ↔ Disjoint S B := by
        rw [Finset.disjoint_insert_left]
        exact ⟨fun h => h.2, fun h => ⟨hxB, h⟩⟩
      by_cases hSB : Disjoint S B
      · have h1 : Disjoint (insert x S) B := hd.mpr hSB
        simp [hxB, hSB, h1, pow_succ]
        ring
      · have h1 : ¬ Disjoint (insert x S) B := fun h => hSB (hd.mp h)
        simp [hxB, hSB, h1]

lemma sum_walshChar_univ {V : Type u} [Fintype V] [DecidableEq V] (B : Finset V) :
    ∑ T : Finset V, walshChar T B = if B = ∅ then (2 : ℝ) ^ Fintype.card V else 0 := by
  have huniv : (Finset.univ : Finset (Finset V)) = (Finset.univ : Finset V).powerset := by
    ext A; simp
  rw [huniv, sum_walshChar_powerset]
  have hd : Disjoint (Finset.univ : Finset V) B ↔ B = ∅ := by
    simp [Finset.disjoint_iff_inter_eq_empty]
  simp [hd]

lemma sum_walshChar_mul {V : Type u} [Fintype V] [DecidableEq V] (C S : Finset V) :
    ∑ B : Finset V, walshChar C B * walshChar S B =
      if C = S then (2 : ℝ) ^ Fintype.card V else 0 := by
  have h1 : ∀ B : Finset V, walshChar C B * walshChar S B = walshChar B (symmDiff C S) := by
    intro B
    rw [← walshChar_symmDiff_left, walshChar_comm]
  simp_rw [h1, sum_walshChar_univ]
  have hsd : symmDiff C S = ∅ ↔ C = S := symmDiff_eq_bot
  simp [hsd]

/-- Walsh inversion formula: `h(A) = ∑_T ĥ(T) χ_T(A)`. -/
theorem walsh_inversion {V : Type u} [Fintype V] [DecidableEq V]
    (h : Finset V → ℝ) (A : Finset V) :
    ∑ T : Finset V, walshCoeff h T * walshChar T A = h A := by
  unfold walshCoeff
  have hpow : (2 : ℝ) ^ Fintype.card V ≠ 0 := by positivity
  calc
    ∑ T : Finset V, ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V * ∑ B : Finset V, h B * walshChar T B) *
        walshChar T A
      = ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
          ∑ T : Finset V, ∑ B : Finset V, h B * (walshChar T B * walshChar T A) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [mul_assoc]
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun B _ => by ring
    _ = ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
          ∑ B : Finset V, h B * ∑ T : Finset V, walshChar B T * walshChar A T := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun B _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [walshChar_comm T B, walshChar_comm T A]
    _ = ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
          ∑ B : Finset V, h B * (if B = A then (2 : ℝ) ^ Fintype.card V else 0) := by
            congr 1
            refine Finset.sum_congr rfl fun B _ => ?_
            rw [sum_walshChar_mul]
    _ = h A := by
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            field_simp [hpow]

/-- Parseval's identity on the Boolean cube:
`∑_T ĥ(T)^2 = 2^{-|V|} ∑_A h(A)^2`. -/
theorem walsh_parseval {V : Type u} [Fintype V] [DecidableEq V]
    (h : Finset V → ℝ) :
    ∑ T : Finset V, (walshCoeff h T) ^ 2 =
      ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) * ∑ A : Finset V, (h A) ^ 2 := by
  have hsq : ∀ T : Finset V,
      (walshCoeff h T) ^ 2 =
        ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
          ∑ A : Finset V, walshCoeff h T * (h A * walshChar T A) := by
    intro T
    rw [sq]
    conv_lhs => rhs; unfold walshCoeff
    rw [mul_left_comm, Finset.mul_sum]
  calc
    ∑ T : Finset V, (walshCoeff h T) ^ 2
      = ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
          ∑ T : Finset V, ∑ A : Finset V, walshCoeff h T * (h A * walshChar T A) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun T _ => hsq T
    _ = ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
          ∑ A : Finset V, h A * ∑ T : Finset V, walshCoeff h T * walshChar T A := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun T _ => by ring
    _ = ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) * ∑ A : Finset V, (h A) ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [walsh_inversion, sq]

/-- Parseval for any `{-1, 1}`-valued function: `∑_T ĥ(T)^2 = 1`. -/
theorem walsh_parseval_sign {V : Type u} [Fintype V] [DecidableEq V]
    (h : Finset V → ℝ) (hpm : ∀ A, h A = 1 ∨ h A = -1) :
    ∑ T : Finset V, (walshCoeff h T) ^ 2 = 1 := by
  rw [walsh_parseval]
  have h1 : ∀ A : Finset V, (h A) ^ 2 = 1 := by
    intro A
    rcases hpm A with hA | hA <;> simp [hA]
  simp_rw [h1]
  have hcard : (Finset.univ : Finset (Finset V)).card = 2 ^ Fintype.card V := by
    simp [Fintype.card_finset]
  have hpow : (2 : ℝ) ^ Fintype.card V ≠ 0 := by positivity
  simp only [Finset.sum_const, hcard, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  field_simp [hpow]

/-- Odd functions (`h(Aᶜ) = -h(A)`) have vanishing even-degree Walsh coefficients. -/
theorem walshCoeff_eq_zero_of_even {V : Type u} [Fintype V] [DecidableEq V]
    (h : Finset V → ℝ) (hodd : ∀ A : Finset V, h Aᶜ = -h A)
    {T : Finset V} (heven : Even T.card) :
    walshCoeff h T = 0 := by
  have hneg : walshCoeff h T = -walshCoeff h T := by
    unfold walshCoeff
    rw [← mul_neg]
    congr 1
    let eCompl : Finset V ≃ Finset V := ⟨compl, compl, compl_compl, compl_compl⟩
    have hbij : ∑ A : Finset V, h A * walshChar T A = ∑ A : Finset V, h Aᶜ * walshChar T Aᶜ :=
      Fintype.sum_equiv eCompl (fun A => h A * walshChar T A) (fun A => h Aᶜ * walshChar T Aᶜ)
        (fun A => by simp [eCompl])
    conv_lhs => rw [hbij]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [hodd A, walshChar_compl_right]
    obtain ⟨k, hk⟩ := heven
    have hpow1 : (-1 : ℝ) ^ T.card = 1 := by
      rw [hk, ← two_mul, pow_mul]
      norm_num
    rw [hpow1]
    ring
  linarith

/-! ## Elementary inner product, Gram–Schmidt, and Bessel on `L → ℝ` -/

/-- Dot product restricted to a finite family `L`. -/
def dotL {V : Type u} [DecidableEq V]
    (L : Finset (Finset V)) (f g : Finset V → ℝ) : ℝ :=
  ∑ A ∈ L, f A * g A

lemma dotL_comm {V : Type u} [DecidableEq V] (L : Finset (Finset V)) (f g : Finset V → ℝ) :
    dotL L f g = dotL L g f := by
  unfold dotL
  refine Finset.sum_congr rfl fun A _ => mul_comm _ _

lemma dotL_self_nonneg {V : Type u} [DecidableEq V] (L : Finset (Finset V)) (f : Finset V → ℝ) :
    0 ≤ dotL L f f := by
  unfold dotL
  exact Finset.sum_nonneg fun A _ => mul_self_nonneg (f A)

lemma dotL_self_eq_zero {V : Type u} [DecidableEq V] (L : Finset (Finset V)) (f : Finset V → ℝ)
    (h0 : dotL L f f = 0) : ∀ A ∈ L, f A = 0 := by
  intro A hA
  have hsum : ∀ B ∈ L, f B * f B = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun B _ => mul_self_nonneg (f B))).mp h0
  exact mul_self_eq_zero.mp (hsum A hA)

lemma dotL_sub_left {V : Type u} [DecidableEq V] (L : Finset (Finset V)) (f₁ f₂ g : Finset V → ℝ) :
    dotL L (fun A => f₁ A - f₂ A) g = dotL L f₁ g - dotL L f₂ g := by
  unfold dotL
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ => by ring

lemma dotL_smul_left {V : Type u} [DecidableEq V] (L : Finset (Finset V)) (c : ℝ)
    (f g : Finset V → ℝ) :
    dotL L (fun A => c * f A) g = c * dotL L f g := by
  unfold dotL
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => by ring

lemma dotL_sum_left {V : Type u} [DecidableEq V] {ι : Type*} (s : Finset ι)
    (L : Finset (Finset V)) (f : ι → Finset V → ℝ) (g : Finset V → ℝ) :
    dotL L (fun A => ∑ i ∈ s, f i A) g = ∑ i ∈ s, dotL L (f i) g := by
  unfold dotL
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

/-- Bessel's inequality on `L → ℝ` for any finite orthonormal family `e`. -/
lemma bessel_dotL {V : Type u} [DecidableEq V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Finset (Finset V)) (e : ι → Finset V → ℝ)
    (horth : ∀ i j : ι, dotL L (e i) (e j) = if i = j then 1 else 0)
    (g : Finset V → ℝ) :
    ∑ i : ι, (dotL L (e i) g) ^ 2 ≤ dotL L g g := by
  let r : Finset V → ℝ := fun A => g A - ∑ i : ι, dotL L (e i) g * e i A
  have hr : 0 ≤ dotL L r r := dotL_self_nonneg L r
  have hexp : dotL L r r = dotL L g g - ∑ i : ι, (dotL L (e i) g) ^ 2 := by
    have h1 : dotL L r g = dotL L g g - ∑ i : ι, (dotL L (e i) g) ^ 2 := by
      rw [dotL_sub_left, dotL_sum_left]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dotL_smul_left, sq]
    have h2 : ∀ j : ι, dotL L r (e j) = 0 := by
      intro j
      rw [dotL_sub_left, dotL_sum_left]
      have hsum : ∑ i : ι, dotL L (fun A => dotL L (e i) g * e i A) (e j) = dotL L (e j) g := by
        calc
          ∑ i : ι, dotL L (fun A => dotL L (e i) g * e i A) (e j)
            = ∑ i : ι, dotL L (e i) g * (if i = j then 1 else 0) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [dotL_smul_left, horth i j]
          _ = dotL L (e j) g := by simp
      rw [hsum, dotL_comm L g (e j), sub_self]
    change dotL L (fun A => g A - ∑ i : ι, dotL L (e i) g * e i A) r = _
    rw [dotL_sub_left, dotL_sum_left]
    have hzero : ∑ i : ι, dotL L (fun A => dotL L (e i) g * e i A) r = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [dotL_smul_left, dotL_comm L (e i) r, h2 i, mul_zero]
    rw [hzero, sub_zero, dotL_comm L g r, h1]
  linarith

/-- The convolution operator `H` with multiplier `h` in the Walsh basis:
`(H f)(A) = ∑_B ĥ(A Δ B) f(B)`. -/
noncomputable def hop {V : Type u} [Fintype V] [DecidableEq V]
    (h : Finset V → ℝ) (f : Finset V → ℝ) (A : Finset V) : ℝ :=
  ∑ B : Finset V, walshCoeff h (symmDiff A B) * f B

/-- Restriction `H_L` of `H` to a family `L`. -/
noncomputable def hopL {V : Type u} [Fintype V] [DecidableEq V]
    (h : Finset V → ℝ) (L : Finset (Finset V)) (f : Finset V → ℝ) (A : Finset V) : ℝ :=
  ∑ B ∈ L, walshCoeff h (symmDiff A B) * f B

lemma hopL_symm {V : Type u} [Fintype V] [DecidableEq V]
    (h : Finset V → ℝ) (L : Finset (Finset V)) (f g : Finset V → ℝ) :
    dotL L f (hopL h L g) = dotL L (hopL h L f) g := by
  unfold dotL hopL
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [symmDiff_comm A B]
  ring

lemma hopL_sub {V : Type u} [Fintype V] [DecidableEq V]
    (h : Finset V → ℝ) (L : Finset (Finset V)) (f₁ f₂ : Finset V → ℝ) (A : Finset V) :
    hopL h L (fun B => f₁ B - f₂ B) A = hopL h L f₁ A - hopL h L f₂ A := by
  unfold hopL
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun B _ => by ring

lemma hopL_smul {V : Type u} [Fintype V] [DecidableEq V]
    (h : Finset V → ℝ) (L : Finset (Finset V)) (c : ℝ) (f : Finset V → ℝ) (A : Finset V) :
    hopL h L (fun B => c * f B) A = c * hopL h L f A := by
  unfold hopL
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => by ring

lemma hopL_sum {V : Type u} [Fintype V] [DecidableEq V] {ι : Type*} (s : Finset ι)
    (h : Finset V → ℝ) (L : Finset (Finset V)) (f : ι → Finset V → ℝ) (A : Finset V) :
    hopL h L (fun B => ∑ i ∈ s, f i B) A = ∑ i ∈ s, hopL h L (f i) A := by
  unfold hopL
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Gram–Schmidt orthonormalization preserving an `ε`-eigenspace of `H_L`. -/
lemma gram_schmidt_eigen {V : Type u} [Fintype V] [DecidableEq V]
    (h : Finset V → ℝ) (L : Finset (Finset V)) (ε : ℝ) :
    ∀ (m : ℕ) (v : Fin m → Finset V → ℝ),
      (∀ c : Fin m → ℝ, (∀ A ∈ L, ∑ i : Fin m, c i * v i A = 0) → ∀ i, c i = 0) →
      (∀ i : Fin m, ∀ A ∈ L, hopL h L (v i) A = ε * v i A) →
      ∃ u : Fin m → Finset V → ℝ,
        (∀ i j : Fin m, dotL L (u i) (u j) = if i = j then 1 else 0) ∧
        (∀ i : Fin m, ∀ A ∈ L, hopL h L (u i) A = ε * u i A) ∧
        (∀ i : Fin m, ∃ coeff : Fin m → ℝ, ∀ A ∈ L, u i A = ∑ j : Fin m, coeff j * v j A) := by
  intro m
  induction m with
  | zero =>
    intro _ _ _
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    intro v hlin heig
    let v' : Fin m → Finset V → ℝ := fun i => v i.castSucc
    have hlin' : ∀ c : Fin m → ℝ, (∀ A ∈ L, ∑ i : Fin m, c i * v' i A = 0) → ∀ i, c i = 0 := by
      intro c hc
      let cFull : Fin (m + 1) → ℝ := Fin.snoc c 0
      have hfull : ∀ A ∈ L, ∑ i : Fin (m + 1), cFull i * v i A = 0 := by
        intro A hA
        rw [Fin.sum_univ_castSucc]
        simp [cFull, v', hc A hA]
      intro i
      have := hlin cFull hfull i.castSucc
      simpa [cFull] using this
    have heig' : ∀ i : Fin m, ∀ A ∈ L, hopL h L (v' i) A = ε * v' i A :=
      fun i A hA => heig i.castSucc A hA
    obtain ⟨u', horth', heig_u', hspan'⟩ := ih v' hlin' heig'
    let w : Finset V → ℝ := fun A =>
      v (Fin.last m) A - ∑ j : Fin m, dotL L (v (Fin.last m)) (u' j) * u' j A
    have hw_orth : ∀ j : Fin m, dotL L w (u' j) = 0 := by
      intro j
      rw [dotL_sub_left, dotL_sum_left]
      have hsum :
          ∑ i : Fin m, dotL L (fun A => dotL L (v (Fin.last m)) (u' i) * u' i A) (u' j) =
            dotL L (v (Fin.last m)) (u' j) := by
        calc
          ∑ i : Fin m, dotL L (fun A => dotL L (v (Fin.last m)) (u' i) * u' i A) (u' j)
            = ∑ i : Fin m, dotL L (v (Fin.last m)) (u' i) * (if i = j then 1 else 0) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [dotL_smul_left, horth' i j]
          _ = dotL L (v (Fin.last m)) (u' j) := by simp
      rw [hsum, sub_self]
    have hw_span : ∃ coeff : Fin (m + 1) → ℝ,
        coeff (Fin.last m) = 1 ∧ ∀ A ∈ L, w A = ∑ k : Fin (m + 1), coeff k * v k A := by
      choose cMat hcMat using hspan'
      let coeff : Fin (m + 1) → ℝ :=
        Fin.snoc (fun k : Fin m => - ∑ j : Fin m, dotL L (v (Fin.last m)) (u' j) * cMat j k) 1
      refine ⟨coeff, by simp [coeff], fun A hA => ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [coeff, Fin.snoc_last, Fin.snoc_castSucc, one_mul]
      have hrewrite :
          ∑ j : Fin m, dotL L (v (Fin.last m)) (u' j) * u' j A =
            ∑ k : Fin m, (∑ j : Fin m, dotL L (v (Fin.last m)) (u' j) * cMat j k) *
              v k.castSucc A := by
        calc
          ∑ j : Fin m, dotL L (v (Fin.last m)) (u' j) * u' j A
            = ∑ j : Fin m, ∑ k : Fin m,
                dotL L (v (Fin.last m)) (u' j) * (cMat j k * v' k A) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [hcMat j A hA, Finset.mul_sum]
          _ = ∑ k : Fin m, ∑ j : Fin m,
                dotL L (v (Fin.last m)) (u' j) * cMat j k * v k.castSucc A := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
                  simp only [v']; ring
          _ = ∑ k : Fin m, (∑ j : Fin m, dotL L (v (Fin.last m)) (u' j) * cMat j k) *
                v k.castSucc A := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.sum_mul]
      dsimp only [w]
      rw [hrewrite]
      simp [Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]
    have hw_pos : 0 < dotL L w w := by
      have hge := dotL_self_nonneg L w
      rcases lt_or_eq_of_le hge with hlt | heq
      · exact hlt
      · exfalso
        have hzero : ∀ A ∈ L, w A = 0 := dotL_self_eq_zero L w heq.symm
        obtain ⟨coeff, hlast, hc⟩ := hw_span
        have hsum0 : ∀ A ∈ L, ∑ k : Fin (m + 1), coeff k * v k A = 0 := by
          intro A hA; rw [← hc A hA, hzero A hA]
        have h0 := hlin coeff hsum0 (Fin.last m)
        linarith
    have hnorm_pos : 0 < Real.sqrt (dotL L w w) := Real.sqrt_pos.mpr hw_pos
    let normInv : ℝ := 1 / Real.sqrt (dotL L w w)
    let wNorm : Finset V → ℝ := fun A => normInv * w A
    let u : Fin (m + 1) → Finset V → ℝ := Fin.snoc u' wNorm
    have hw_eig : ∀ A ∈ L, hopL h L w A = ε * w A := by
      intro A hA
      dsimp only [w]
      rw [hopL_sub, hopL_sum, heig (Fin.last m) A hA]
      have hsum : ∑ j : Fin m, hopL h L (fun B => dotL L (v (Fin.last m)) (u' j) * u' j B) A =
          ε * ∑ j : Fin m, dotL L (v (Fin.last m)) (u' j) * u' j A := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hopL_smul, heig_u' j A hA]
        ring
      rw [hsum]
      ring
    refine ⟨u, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [u, Fin.snoc_last, ite_true]
          dsimp only [wNorm, normInv]
          rw [dotL_smul_left, dotL_comm L w (fun A => 1 / Real.sqrt (dotL L w w) * w A),
            dotL_smul_left]
          have hsq : Real.sqrt (dotL L w w) * Real.sqrt (dotL L w w) = dotL L w w :=
            Real.mul_self_sqrt (le_of_lt hw_pos)
          have hne : Real.sqrt (dotL L w w) ≠ 0 := ne_of_gt hnorm_pos
          field_simp [hne]
          linarith
        · have hne : (Fin.last m : Fin (m + 1)) ≠ j'.castSucc := (Fin.castSucc_lt_last j').ne'
          simp only [u, Fin.snoc_last, Fin.snoc_castSucc, hne, ite_false]
          dsimp only [wNorm]
          rw [dotL_smul_left, hw_orth j', mul_zero]
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · have hne : i'.castSucc ≠ (Fin.last m : Fin (m + 1)) := (Fin.castSucc_lt_last i').ne
          simp only [u, Fin.snoc_last, Fin.snoc_castSucc, hne, ite_false]
          dsimp only [wNorm]
          rw [dotL_comm L (u' i'), dotL_smul_left, hw_orth i', mul_zero]
        · simp only [u, Fin.snoc_castSucc, Fin.castSucc_inj]
          exact horth' i' j'
    · intro i A hA
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [u, Fin.snoc_last]
        dsimp only [wNorm]
        rw [hopL_smul, hw_eig A hA]
        ring
      · simp only [u, Fin.snoc_castSucc]
        exact heig_u' i' A hA
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · obtain ⟨coeff, _, hcw⟩ := hw_span
        refine ⟨fun k => normInv * coeff k, fun A hA => ?_⟩
        simp only [u, Fin.snoc_last]
        dsimp only [wNorm]
        rw [hcw A hA, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      · obtain ⟨coeff', hc'⟩ := hspan' i'
        refine ⟨Fin.snoc coeff' 0, fun A hA => ?_⟩
        simp only [u, Fin.snoc_castSucc]
        rw [Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last, hc' A hA, v']

/-! ## Walsh operator eigenvectors and proof of Lemma 2.1 -/

lemma hop_walshChar {V : Type u} [Fintype V] [DecidableEq V]
    (h : Finset V → ℝ) (S A : Finset V) :
    hop h (walshChar S) A = h S * walshChar S A := by
  unfold hop walshCoeff
  have hpow : (2 : ℝ) ^ Fintype.card V ≠ 0 := by positivity
  calc
    ∑ B : Finset V,
        (((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
          ∑ C : Finset V, h C * walshChar (symmDiff A B) C) * walshChar S B
      = ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
          ∑ B : Finset V, ∑ C : Finset V,
            h C * walshChar C A * (walshChar C B * walshChar S B) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun B _ => ?_
              rw [mul_assoc]
              congr 1
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun C _ => ?_
              rw [walshChar_comm (symmDiff A B) C, walshChar_symmDiff_right C A B]
              ring
    _ = ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
          ∑ C : Finset V, h C * walshChar C A *
            ∑ B : Finset V, walshChar C B * walshChar S B := by
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun C _ => ?_
              rw [Finset.mul_sum]
    _ = ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
          ∑ C : Finset V, h C * walshChar C A *
            (if C = S then (2 : ℝ) ^ Fintype.card V else 0) := by
              congr 1
              refine Finset.sum_congr rfl fun C _ => ?_
              rw [sum_walshChar_mul]
    _ = h S * walshChar S A := by
              simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
              field_simp [hpow]

/-- Indicator vector `p_A(B) = 1_{B ⊆ A}`. -/
def pVec {V : Type u} [DecidableEq V] (A B : Finset V) : ℝ :=
  if B ⊆ A then 1 else 0

/-- Signed indicator vector `q_A(B) = χ_V(B) p_A(B)`. -/
def qVec {V : Type u} [Fintype V] [DecidableEq V] (A B : Finset V) : ℝ :=
  walshChar Finset.univ B * pVec A B

lemma pVec_eq_sum_walshChar {V : Type u} [Fintype V] [DecidableEq V] (A B : Finset V) :
    pVec A B = ((1 : ℝ) / (2 : ℝ) ^ Aᶜ.card) * ∑ S ∈ Aᶜ.powerset, walshChar S B := by
  rw [sum_walshChar_powerset]
  have hd : Disjoint Aᶜ B ↔ B ⊆ A := by
    rw [Finset.disjoint_left]
    constructor
    · intro h x hx
      by_contra hxA
      exact h (Finset.mem_compl.mpr hxA) hx
    · intro h x hxAc hxB
      exact (Finset.mem_compl.mp hxAc) (h hxB)
  have hpow : (2 : ℝ) ^ Aᶜ.card ≠ 0 := by positivity
  unfold pVec
  by_cases hBA : B ⊆ A
  · have hD : Disjoint Aᶜ B := hd.mpr hBA
    simp only [hBA, hD, ite_true]
    field_simp [hpow]
  · have hD : ¬ Disjoint Aᶜ B := fun h => hBA (hd.mp h)
    simp [hBA, hD]

lemma qVec_eq_sum_walshChar {V : Type u} [Fintype V] [DecidableEq V] (A B : Finset V) :
    qVec A B = ((1 : ℝ) / (2 : ℝ) ^ Aᶜ.card) * ∑ S ∈ Aᶜ.powerset, walshChar Sᶜ B := by
  unfold qVec
  rw [pVec_eq_sum_walshChar, mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [walshChar_compl_left]

lemma hopL_pVec {V : Type u} [Fintype V] [DecidableEq V]
    {U L : Finset (Finset V)} (hU : IsUpset U) (hSD : IsSelfDual U) (hL : IsHereditary L)
    {A : Finset V} (hAU : A ∈ U) (hAL : A ∈ L) (B : Finset V) :
    hopL (signOf U) L (pVec A) B = -pVec A B := by
  have hvanish : ∀ C : Finset V, C ∉ L → pVec A C = 0 := by
    intro C hCL
    unfold pVec
    have hns : ¬ C ⊆ A := fun hCA => hCL (hL hAL hCA)
    simp [hns]
  have heq_hop : hopL (signOf U) L (pVec A) B = hop (signOf U) (pVec A) B := by
    unfold hopL hop
    refine Finset.sum_subset (Finset.subset_univ L) fun C _ hCL => ?_
    rw [hvanish C hCL, mul_zero]
  rw [heq_hop]
  unfold hop
  have h1 : ∀ C : Finset V, walshCoeff (signOf U) (symmDiff B C) * pVec A C =
      ((1 : ℝ) / (2 : ℝ) ^ Aᶜ.card) *
        ∑ S ∈ Aᶜ.powerset, walshCoeff (signOf U) (symmDiff B C) * walshChar S C := by
    intro C
    rw [pVec_eq_sum_walshChar, mul_left_comm, Finset.mul_sum]
  calc
    ∑ C : Finset V, walshCoeff (signOf U) (symmDiff B C) * pVec A C
      = ((1 : ℝ) / (2 : ℝ) ^ Aᶜ.card) *
          ∑ C : Finset V, ∑ S ∈ Aᶜ.powerset,
            walshCoeff (signOf U) (symmDiff B C) * walshChar S C := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun C _ => h1 C
    _ = ((1 : ℝ) / (2 : ℝ) ^ Aᶜ.card) *
          ∑ S ∈ Aᶜ.powerset, ∑ C : Finset V,
            walshCoeff (signOf U) (symmDiff B C) * walshChar S C := by
              rw [Finset.sum_comm]
    _ = ((1 : ℝ) / (2 : ℝ) ^ Aᶜ.card) *
          ∑ S ∈ Aᶜ.powerset, -walshChar S B := by
              congr 1
              refine Finset.sum_congr rfl fun S hS => ?_
              change hop (signOf U) (walshChar S) B = -walshChar S B
              rw [hop_walshChar]
              have hSAc : S ⊆ Aᶜ := Finset.mem_powerset.mp hS
              have hAcnot : Aᶜ ∉ U := (hSD A).mp hAU
              have hSnot : S ∉ U := fun hSU => hAcnot (hU hSU hSAc)
              simp [signOf, hSnot]
    _ = -pVec A B := by
              rw [Finset.sum_neg_distrib, mul_neg, ← pVec_eq_sum_walshChar]

lemma hopL_qVec {V : Type u} [Fintype V] [DecidableEq V]
    {U L : Finset (Finset V)} (hU : IsUpset U) (hL : IsHereditary L)
    {A : Finset V} (hAU : A ∈ U) (hAL : A ∈ L) (B : Finset V) :
    hopL (signOf U) L (qVec A) B = qVec A B := by
  have hvanish : ∀ C : Finset V, C ∉ L → qVec A C = 0 := by
    intro C hCL
    unfold qVec pVec
    have hns : ¬ C ⊆ A := fun hCA => hCL (hL hAL hCA)
    simp [hns]
  have heq_hop : hopL (signOf U) L (qVec A) B = hop (signOf U) (qVec A) B := by
    unfold hopL hop
    refine Finset.sum_subset (Finset.subset_univ L) fun C _ hCL => ?_
    rw [hvanish C hCL, mul_zero]
  rw [heq_hop]
  unfold hop
  have h1 : ∀ C : Finset V, walshCoeff (signOf U) (symmDiff B C) * qVec A C =
      ((1 : ℝ) / (2 : ℝ) ^ Aᶜ.card) *
        ∑ S ∈ Aᶜ.powerset, walshCoeff (signOf U) (symmDiff B C) * walshChar Sᶜ C := by
    intro C
    rw [qVec_eq_sum_walshChar, mul_left_comm, Finset.mul_sum]
  calc
    ∑ C : Finset V, walshCoeff (signOf U) (symmDiff B C) * qVec A C
      = ((1 : ℝ) / (2 : ℝ) ^ Aᶜ.card) *
          ∑ C : Finset V, ∑ S ∈ Aᶜ.powerset,
            walshCoeff (signOf U) (symmDiff B C) * walshChar Sᶜ C := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun C _ => h1 C
    _ = ((1 : ℝ) / (2 : ℝ) ^ Aᶜ.card) *
          ∑ S ∈ Aᶜ.powerset, ∑ C : Finset V,
            walshCoeff (signOf U) (symmDiff B C) * walshChar Sᶜ C := by
              rw [Finset.sum_comm]
    _ = ((1 : ℝ) / (2 : ℝ) ^ Aᶜ.card) *
          ∑ S ∈ Aᶜ.powerset, walshChar Sᶜ B := by
              congr 1
              refine Finset.sum_congr rfl fun S hS => ?_
              change hop (signOf U) (walshChar Sᶜ) B = walshChar Sᶜ B
              rw [hop_walshChar]
              have hSAc : S ⊆ Aᶜ := Finset.mem_powerset.mp hS
              have hASc : A ⊆ Sᶜ := by
                intro x hxA
                exact Finset.mem_compl.mpr fun hxS => (Finset.mem_compl.mp (hSAc hxS)) hxA
              have hScU : Sᶜ ∈ U := hU hAU hASc
              simp [signOf, hScU]
    _ = qVec A B := by
              rw [← qVec_eq_sum_walshChar]

/-- Upper-triangular linear independence of `{w(A) · p_A}` on `L`. -/
lemma linear_indep_weighted_pVec {V : Type u} [DecidableEq V]
    (S L : Finset (Finset V)) (hSL : S ⊆ L)
    (w : Finset V → ℝ) (hw : ∀ B, w B ≠ 0)
    (c : Finset V → ℝ)
    (hzero : ∀ B ∈ L, ∑ A ∈ S, c A * (w B * pVec A B) = 0) :
    ∀ A ∈ S, c A = 0 := by
  by_contra hnot
  push Not at hnot
  let T := S.filter (fun A => c A ≠ 0)
  have hTne : T.Nonempty := by
    obtain ⟨A, hAS, hcA⟩ := hnot
    exact ⟨A, Finset.mem_filter.mpr ⟨hAS, hcA⟩⟩
  obtain ⟨A₀, hA₀T, hmax⟩ := Finset.exists_max_image T Finset.card hTne
  have hA₀S : A₀ ∈ S := (Finset.mem_filter.mp hA₀T).1
  have hcA₀ : c A₀ ≠ 0 := (Finset.mem_filter.mp hA₀T).2
  have heval := hzero A₀ (hSL hA₀S)
  have hsingle : ∑ A ∈ S, c A * (w A₀ * pVec A A₀) = c A₀ * w A₀ := by
    rw [← Finset.add_sum_erase S _ hA₀S]
    have hrest : ∑ A ∈ S.erase A₀, c A * (w A₀ * pVec A A₀) = 0 := by
      refine Finset.sum_eq_zero fun A hA => ?_
      have hne : A ≠ A₀ := (Finset.mem_erase.mp hA).1
      have hAS : A ∈ S := (Finset.mem_erase.mp hA).2
      by_cases hcA : c A = 0
      · simp [hcA]
      · have hAT : A ∈ T := Finset.mem_filter.mpr ⟨hAS, hcA⟩
        have hcard : A.card ≤ A₀.card := hmax A hAT
        have hnsub : ¬ A₀ ⊆ A := by
          intro hsub
          exact hne (Finset.eq_of_subset_of_card_le hsub hcard).symm
        simp [pVec, hnsub]
    rw [hrest, add_zero]
    simp [pVec]
  rw [hsingle] at heval
  exact (mul_ne_zero hcA₀ (hw A₀)) heval

lemma sum_sq_hopL_eq_collision {V : Type u} [Fintype V] [DecidableEq V]
    (h : Finset V → ℝ) (L : Finset (Finset V)) :
    ∑ B ∈ L, ∑ A ∈ L, (walshCoeff h (symmDiff A B)) ^ 2 =
      ∑ T : Finset V, (collisionCount L T : ℝ) * (walshCoeff h T) ^ 2 := by
  have hinner : ∀ A ∈ L,
      ∑ B ∈ L, (walshCoeff h (symmDiff A B)) ^ 2 =
        ∑ T : Finset V, (if symmDiff A T ∈ L then (1 : ℝ) else 0) * (walshCoeff h T) ^ 2 := by
    intro A _
    have h1 :
        ∑ T : Finset V, (if symmDiff A T ∈ L then (1 : ℝ) else 0) * (walshCoeff h T) ^ 2 =
          ∑ T ∈ (Finset.univ : Finset (Finset V)).filter (fun T => symmDiff A T ∈ L),
            (walshCoeff h T) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
    rw [h1]
    refine Finset.sum_nbij (fun B => symmDiff A B) ?_ ?_ ?_ ?_
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : symmDiff A (symmDiff A B) = B := symmDiff_symmDiff_cancel_left A B
      rwa [this]
    · intro B₁ _ B₂ _ heq
      have h1 := congrArg (symmDiff A) heq
      simpa [symmDiff_symmDiff_cancel_left] using h1
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      exact ⟨symmDiff A T, hT, symmDiff_symmDiff_cancel_left A T⟩
    · intro B _
      rfl
  rw [Finset.sum_comm]
  calc
    ∑ A ∈ L, ∑ B ∈ L, (walshCoeff h (symmDiff A B)) ^ 2
      = ∑ A ∈ L, ∑ T : Finset V,
          (if symmDiff A T ∈ L then (1 : ℝ) else 0) * (walshCoeff h T) ^ 2 :=
            Finset.sum_congr rfl hinner
    _ = ∑ T : Finset V,
          (∑ A ∈ L, if symmDiff A T ∈ L then (1 : ℝ) else 0) * (walshCoeff h T) ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun T _ => by rw [Finset.sum_mul]
    _ = ∑ T : Finset V, (collisionCount L T : ℝ) * (walshCoeff h T) ^ 2 := by
            refine Finset.sum_congr rfl fun T _ => ?_
            unfold collisionCount
            rw [Finset.card_filter, Nat.cast_sum]
            congr 1
            refine Finset.sum_congr rfl fun A _ => by simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- **Lemma 2.1 (First inequality)**:
`|U ∩ L| ≤ (1/2) ∑_T N_L(T) ĥ(T)²` for every self-dual upset `U` and downset `L`. -/
theorem trace_lower_bound {V : Type u} [Fintype V] [DecidableEq V]
    (U L : Finset (Finset V))
    (hU : IsUpset U) (hSD : IsSelfDual U) (hL : IsHereditary L) :
    ((U ∩ L).card : ℝ) ≤
      (1 / 2 : ℝ) * ∑ T : Finset V,
        (collisionCount L T : ℝ) * (walshCoeff (signOf U) T) ^ 2 := by
  let S := U ∩ L
  let m := S.card
  let eS : Fin m ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let vp : Fin m → Finset V → ℝ := fun i => pVec (eS i).1
  let vq : Fin m → Finset V → ℝ := fun i => qVec (eS i).1
  have hS_sub : S ⊆ L := Finset.inter_subset_right
  have hlin_p : ∀ c : Fin m → ℝ, (∀ B ∈ L, ∑ i : Fin m, c i * vp i B = 0) → ∀ i, c i = 0 := by
    intro c hc i
    let cF : Finset V → ℝ := fun A => if hA : A ∈ S then c (eS.symm ⟨A, hA⟩) else 0
    have hzero : ∀ B ∈ L, ∑ A ∈ S, cF A * ((1 : ℝ) * pVec A B) = 0 := by
      intro B hB
      have hrew : ∑ A ∈ S, cF A * ((1 : ℝ) * pVec A B) = ∑ j : Fin m, c j * vp j B := by
        rw [← Finset.sum_attach S]
        refine Fintype.sum_equiv eS.symm _ _ fun A => ?_
        simp [cF, vp, A.2]
      rw [hrew, hc B hB]
    have h0 := linear_indep_weighted_pVec S L hS_sub (fun _ => 1) (fun _ => one_ne_zero) cF hzero
      (eS i).1 (eS i).2
    simpa [cF, (eS i).2] using h0
  have hlin_q : ∀ c : Fin m → ℝ, (∀ B ∈ L, ∑ i : Fin m, c i * vq i B = 0) → ∀ i, c i = 0 := by
    intro c hc i
    let cF : Finset V → ℝ := fun A => if hA : A ∈ S then c (eS.symm ⟨A, hA⟩) else 0
    have hw : ∀ B : Finset V, walshChar Finset.univ B ≠ 0 := by
      intro B; unfold walshChar; positivity
    have hzero : ∀ B ∈ L, ∑ A ∈ S, cF A * (walshChar Finset.univ B * pVec A B) = 0 := by
      intro B hB
      have hrew : ∑ A ∈ S, cF A * (walshChar Finset.univ B * pVec A B) =
          ∑ j : Fin m, c j * vq j B := by
        rw [← Finset.sum_attach S]
        refine Fintype.sum_equiv eS.symm _ _ fun A => ?_
        simp [cF, vq, qVec, A.2]
      rw [hrew, hc B hB]
    have h0 := linear_indep_weighted_pVec S L hS_sub (walshChar Finset.univ) hw cF hzero
      (eS i).1 (eS i).2
    simpa [cF, (eS i).2] using h0
  have heig_p : ∀ i : Fin m, ∀ B ∈ L, hopL (signOf U) L (vp i) B = (-1) * vp i B := by
    intro i B _
    have hmem := (eS i).2
    rw [neg_one_mul]
    exact hopL_pVec hU hSD hL (Finset.mem_inter.mp hmem).1 (Finset.mem_inter.mp hmem).2 B
  have heig_q : ∀ i : Fin m, ∀ B ∈ L, hopL (signOf U) L (vq i) B = (1 : ℝ) * vq i B := by
    intro i B _
    have hmem := (eS i).2
    rw [one_mul]
    exact hopL_qVec hU hL (Finset.mem_inter.mp hmem).1 (Finset.mem_inter.mp hmem).2 B
  obtain ⟨up, horth_p, heig_up, _⟩ := gram_schmidt_eigen (signOf U) L (-1) m vp hlin_p heig_p
  obtain ⟨uq, horth_q, heig_uq, _⟩ := gram_schmidt_eigen (signOf U) L 1 m vq hlin_q heig_q
  have hcross : ∀ i j : Fin m, dotL L (up i) (uq j) = 0 := by
    intro i j
    have h1 : dotL L (hopL (signOf U) L (up i)) (uq j) = -dotL L (up i) (uq j) := by
      unfold dotL
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [heig_up i B hB]; ring
    have h2 : dotL L (up i) (hopL (signOf U) L (uq j)) = dotL L (up i) (uq j) := by
      unfold dotL
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [heig_uq j B hB]; ring
    have hsym := hopL_symm (signOf U) L (up i) (uq j)
    linarith
  let e : Fin m ⊕ Fin m → Finset V → ℝ := Sum.elim up uq
  have horth_e : ∀ k l : Fin m ⊕ Fin m, dotL L (e k) (e l) = if k = l then 1 else 0 := by
    rintro (i | i) (j | j)
    · simpa [e] using horth_p i j
    · simp [e, hcross i j]
    · simp [e, dotL_comm, hcross j i]
    · simpa [e] using horth_q i j
  have he_norm_hop : ∀ k : Fin m ⊕ Fin m,
      dotL L (hopL (signOf U) L (e k)) (hopL (signOf U) L (e k)) = 1 := by
    rintro (i | i)
    · have hsq : dotL L (hopL (signOf U) L (up i)) (hopL (signOf U) L (up i)) =
          dotL L (up i) (up i) := by
        unfold dotL
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [heig_up i B hB]; ring
      simpa [e, hsq] using horth_p i i
    · have hsq : dotL L (hopL (signOf U) L (uq i)) (hopL (signOf U) L (uq i)) =
          dotL L (uq i) (uq i) := by
        unfold dotL
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [heig_uq i B hB]; ring
      simpa [e, hsq] using horth_q i i
  have htrace : (2 : ℝ) * (m : ℝ) ≤
      ∑ B ∈ L, ∑ A ∈ L, (walshCoeff (signOf U) (symmDiff A B)) ^ 2 := by
    calc
      (2 : ℝ) * (m : ℝ)
        = ∑ k : Fin m ⊕ Fin m,
            dotL L (hopL (signOf U) L (e k)) (hopL (signOf U) L (e k)) := by
              simp_rw [he_norm_hop]
              simp [Fintype.card_sum, two_mul]
      _ = ∑ B ∈ L, ∑ k : Fin m ⊕ Fin m,
            (dotL L (e k) (fun A => walshCoeff (signOf U) (symmDiff A B))) ^ 2 := by
              unfold dotL
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun k _ => ?_
              rw [← sq]
              congr 1
              unfold hopL
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [symmDiff_comm B A, mul_comm]
      _ ≤ ∑ B ∈ L, dotL L (fun A => walshCoeff (signOf U) (symmDiff A B))
            (fun A => walshCoeff (signOf U) (symmDiff A B)) := by
              refine Finset.sum_le_sum fun B _ => ?_
              exact bessel_dotL L e horth_e (fun A => walshCoeff (signOf U) (symmDiff A B))
      _ = ∑ B ∈ L, ∑ A ∈ L, (walshCoeff (signOf U) (symmDiff A B)) ^ 2 := by
              unfold dotL
              refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun A _ => (sq _).symm
  rw [sum_sq_hopL_eq_collision] at htrace
  linarith

/-- Collision count upper bound: for any `i ∈ T`, `N_L(T) ≤ 2 |L_i|`. -/
theorem collisionCount_le_two_mul_star {V : Type u} [DecidableEq V]
    (L : Finset (Finset V)) (T : Finset V) {i : V} (hi : i ∈ T) :
    collisionCount L T ≤ 2 * (starAt L i).card := by
  let C := L.filter (fun A => symmDiff A T ∈ L)
  let C1 := C.filter (fun A => i ∈ A)
  let C0 := C.filter (fun A => i ∉ A)
  have hpart : C.card = C1.card + C0.card := by
    have hunion : C = C1 ∪ C0 := by
      ext A
      simp only [C1, C0, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint C1 C0 := by
      rw [Finset.disjoint_left]
      intro A h1 h0
      exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcancel : ∀ X : Finset V, symmDiff (symmDiff X T) T = X := by
    intro X
    rw [symmDiff_comm (symmDiff X T) T, symmDiff_comm X T, symmDiff_symmDiff_cancel_left]
  have hbij : C0.card = C1.card := by
    refine Finset.card_bij (fun A _ => symmDiff A T) ?_ ?_ ?_
    · intro A hA
      have hAC : A ∈ C := (Finset.mem_filter.mp hA).1
      have hiA : i ∉ A := (Finset.mem_filter.mp hA).2
      have hAL : A ∈ L := (Finset.mem_filter.mp hAC).1
      have hATL : symmDiff A T ∈ L := (Finset.mem_filter.mp hAC).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hATL, ?_⟩, ?_⟩
      · rwa [hcancel]
      · exact Finset.mem_symmDiff.mpr (Or.inr ⟨hi, hiA⟩)
    · intro A₁ _ A₂ _ heq
      have h := congrArg (fun X => symmDiff X T) heq
      simpa [hcancel] using h
    · intro B hB
      have hBC : B ∈ C := (Finset.mem_filter.mp hB).1
      have hiB : i ∈ B := (Finset.mem_filter.mp hB).2
      have hBL : B ∈ L := (Finset.mem_filter.mp hBC).1
      have hBTL : symmDiff B T ∈ L := (Finset.mem_filter.mp hBC).2
      refine ⟨symmDiff B T, ?_, hcancel B⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hBTL, ?_⟩, ?_⟩
      · rwa [hcancel]
      · intro hiBT
        rcases Finset.mem_symmDiff.mp hiBT with ⟨_, hniT⟩ | ⟨_, hniB⟩
        · exact hniT hi
        · exact hniB hiB
  have hsub : C1 ⊆ starAt L i := by
    intro A hA
    have hAC : A ∈ C := (Finset.mem_filter.mp hA).1
    have hiA : i ∈ A := (Finset.mem_filter.mp hA).2
    have hAL : A ∈ L := (Finset.mem_filter.mp hAC).1
    exact Finset.mem_filter.mpr ⟨hAL, hiA⟩
  have hle : C1.card ≤ (starAt L i).card := Finset.card_le_card hsub
  change C.card ≤ 2 * (starAt L i).card
  omega

/-- **Lemma 2.1 (Second inequality)**:
`(1/2) ∑_T N_L(T) ĥ(T)² ≤ max_i |L_i|`. -/
theorem trace_upper_bound {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (U L : Finset (Finset V)) (hSD : IsSelfDual U) :
    (1 / 2 : ℝ) * ∑ T : Finset V,
      (collisionCount L T : ℝ) * (walshCoeff (signOf U) T) ^ 2 ≤
      (maxStarSize Finset.univ L : ℝ) := by
  have hodd : ∀ A : Finset V, signOf U Aᶜ = -signOf U A := by
    intro A
    unfold signOf
    by_cases hA : A ∈ U
    · have hAc : Aᶜ ∉ U := (hSD A).mp hA
      simp [hA, hAc]
    · have hAc : Aᶜ ∈ U := by
        by_contra h
        exact hA ((hSD A).mpr h)
      simp [hA, hAc]
  have hpm : ∀ A : Finset V, signOf U A = 1 ∨ signOf U A = -1 := by
    intro A; unfold signOf; split_ifs <;> simp
  have hterm : ∀ T : Finset V,
      (collisionCount L T : ℝ) * (walshCoeff (signOf U) T) ^ 2 ≤
        (2 * (maxStarSize Finset.univ L : ℝ)) * (walshCoeff (signOf U) T) ^ 2 := by
    intro T
    by_cases hTe : T = ∅
    · subst hTe
      have h0 : walshCoeff (signOf U) ∅ = 0 :=
        walshCoeff_eq_zero_of_even (signOf U) hodd (by simp)
      simp [h0]
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
      have hc : collisionCount L T ≤ 2 * (starAt L i).card :=
        collisionCount_le_two_mul_star L T hi
      have hmax : (starAt L i).card ≤ maxStarSize Finset.univ L :=
        Finset.le_sup (f := fun x => (starAt L x).card) (Finset.mem_univ i)
      have hle : (collisionCount L T : ℝ) ≤ 2 * (maxStarSize Finset.univ L : ℝ) := by
        exact_mod_cast le_trans hc (Nat.mul_le_mul_left 2 hmax)
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  calc
    (1 / 2 : ℝ) * ∑ T : Finset V, (collisionCount L T : ℝ) * (walshCoeff (signOf U) T) ^ 2
      ≤ (1 / 2 : ℝ) * ∑ T : Finset V,
          (2 * (maxStarSize Finset.univ L : ℝ)) * (walshCoeff (signOf U) T) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T _ => hterm T) (by norm_num)
    _ = (maxStarSize Finset.univ L : ℝ) * ∑ T : Finset V, (walshCoeff (signOf U) T) ^ 2 := by
            rw [← Finset.mul_sum]; ring
    _ = (maxStarSize Finset.univ L : ℝ) := by
            rw [walsh_parseval_sign (signOf U) hpm, mul_one]

/-- Every intersecting family on a finite nonempty cube extends to a self-dual upset. -/
theorem exists_selfDual_upset_superset {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (I : Finset (Finset V)) (hI : IsIntersecting I) :
    ∃ U : Finset (Finset V), I ⊆ U ∧ IsUpset U ∧ IsSelfDual U := by
  classical
  let allInt : Finset (Finset (Finset V)) :=
    (Finset.univ : Finset (Finset V)).powerset.filter (fun U => I ⊆ U ∧ IsIntersecting U)
  have hne : allInt.Nonempty := by
    refine ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      Finset.Subset.refl _, hI⟩⟩
  obtain ⟨U, hUmem, hUmax⟩ := Finset.exists_max_image allInt Finset.card hne
  have hIU : I ⊆ U := (Finset.mem_filter.mp hUmem).2.1
  have hUint : IsIntersecting U := (Finset.mem_filter.mp hUmem).2.2
  have hmem_of_int : ∀ A : Finset V, IsIntersecting (insert A U) → A ∈ U := by
    intro A hAint
    by_contra hnot
    have hmem : insert A U ∈ allInt := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.Subset.trans hIU (Finset.subset_insert A U), hAint⟩
    have hcard := hUmax (insert A U) hmem
    rw [Finset.card_insert_of_notMem hnot] at hcard
    omega
  have hUupset : IsUpset U := by
    intro A B hAU hAB
    apply hmem_of_int B
    intro X hX Y hY
    rcases Finset.mem_insert.mp hX with rfl | hXU <;>
    rcases Finset.mem_insert.mp hY with rfl | hYU
    · exact (hUint A hAU A hAU).mono (Finset.inter_subset_inter hAB hAB)
    · exact (hUint A hAU Y hYU).mono (Finset.inter_subset_inter_right hAB)
    · exact (hUint X hXU A hAU).mono (Finset.inter_subset_inter_left hAB)
    · exact hUint X hXU Y hYU
  have hUuniv : (Finset.univ : Finset V) ∈ U := by
    apply hmem_of_int Finset.univ
    intro X hX Y hY
    rcases Finset.mem_insert.mp hX with rfl | hXU <;>
    rcases Finset.mem_insert.mp hY with rfl | hYU
    · simp [Finset.univ_nonempty]
    · have := hUint Y hYU Y hYU
      simpa using this
    · have := hUint X hXU X hXU
      simpa using this
    · exact hUint X hXU Y hYU
  have hUSD : IsSelfDual U := by
    intro A
    constructor
    · intro hAU hAcU
      obtain ⟨x, hx⟩ := hUint A hAU Aᶜ hAcU
      have h1 := (Finset.mem_inter.mp hx).1
      have h2 := Finset.mem_compl.mp (Finset.mem_inter.mp hx).2
      exact h2 h1
    · intro hAcNot
      by_contra hAnot
      have hAne : A.Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty] at he
        subst he
        exact hAcNot (by simpa using hUuniv)
      have hnotInt : ¬ IsIntersecting (insert A U) := fun h => hAnot (hmem_of_int A h)
      unfold IsIntersecting at hnotInt
      push Not at hnotInt
      obtain ⟨X, hX, Y, hY, hXY⟩ := hnotInt
      have hdisj : ∃ C ∈ U, A ∩ C = ∅ := by
        rcases Finset.mem_insert.mp hX with rfl | hXU <;>
        rcases Finset.mem_insert.mp hY with rfl | hYU
        · exfalso; rw [Finset.inter_self] at hXY; exact hAne.ne_empty hXY
        · exact ⟨Y, hYU, hXY⟩
        · exact ⟨X, hXU, by rwa [Finset.inter_comm]⟩
        · exfalso; exact (hUint X hXU Y hYU).ne_empty hXY
      obtain ⟨C, hCU, hAC⟩ := hdisj
      have hCsub : C ⊆ Aᶜ := by
        intro x hxC
        refine Finset.mem_compl.mpr fun hxA => ?_
        have : x ∈ A ∩ C := Finset.mem_inter.mpr ⟨hxA, hxC⟩
        rw [hAC] at this
        exact Finset.notMem_empty x this
      exact hAcNot (hUupset hCU hCsub)
  exact ⟨U, hIU, hUupset, hUSD⟩

/-- **Chvátal's downset theorem** on an arbitrary type `V` (derived from Lemma 2.1):
every intersecting subfamily `I ⊆ L` of a downset `L` satisfies `|I| ≤ max_{x ∈ support L} |L_x|`. -/
theorem chvatal_downset {V : Type u} [DecidableEq V]
    (L I : Finset (Finset V))
    (hL : IsHereditary L) (hIL : I ⊆ L) (hI : IsIntersecting I) :
    I.card ≤ maxStarSize (support L) L := by
  by_cases hIe : I = ∅
  · simp [hIe]
  · obtain ⟨A₀, hA₀I⟩ := Finset.nonempty_iff_ne_empty.mpr hIe
    obtain ⟨x₀, hx₀⟩ := hI A₀ hA₀I A₀ hA₀I
    have hx₀A₀ : x₀ ∈ A₀ := (Finset.mem_inter.mp hx₀).1
    have hx₀S : x₀ ∈ support L := Finset.mem_biUnion.mpr ⟨A₀, hIL hA₀I, hx₀A₀⟩
    let W := {x : V // x ∈ support L}
    have : Nonempty W := ⟨⟨x₀, hx₀S⟩⟩
    let liftSet : Finset W → Finset V := fun S => S.image Subtype.val
    let dropSet : Finset V → Finset W := fun A => Finset.univ.filter (fun x : W => x.1 ∈ A)
    have hlift_drop : ∀ A ∈ L, liftSet (dropSet A) = A := by
      intro A hAL
      ext y
      simp only [liftSet, dropSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨z, _⟩, hzA, rfl⟩; exact hzA
      · intro hyA
        exact ⟨⟨y, Finset.mem_biUnion.mpr ⟨A, hAL, hyA⟩⟩, hyA, rfl⟩
    have hdrop_inj : Set.InjOn dropSet (L : Set (Finset V)) := by
      intro A hA B hB heq
      rw [← hlift_drop A hA, ← hlift_drop B hB, heq]
    let L' : Finset (Finset W) := L.image dropSet
    let I' : Finset (Finset W) := I.image dropSet
    have hI'L' : I' ⊆ L' := Finset.image_subset_image hIL
    have hL'her : IsHereditary L' := by
      intro A' B' hB' hAB
      rw [Finset.mem_image] at hB'
      obtain ⟨B, hBL, rfl⟩ := hB'
      have hsub : liftSet A' ⊆ B := by
        intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨z, hzA', rfl⟩ := hy
        have hz := hAB hzA'
        exact (Finset.mem_filter.mp hz).2
      have hAL : liftSet A' ∈ L := hL hBL hsub
      refine Finset.mem_image.mpr ⟨liftSet A', hAL, ?_⟩
      ext z
      simp only [dropSet, liftSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨w, hw, hwz⟩
        have : w = z := Subtype.ext hwz
        rwa [← this]
      · intro hz; exact ⟨z, hz, rfl⟩
    have hI'int : IsIntersecting I' := by
      intro A' hA' B' hB'
      obtain ⟨A, hAI, rfl⟩ := Finset.mem_image.mp hA'
      obtain ⟨B, hBI, rfl⟩ := Finset.mem_image.mp hB'
      obtain ⟨y, hy⟩ := hI A hAI B hBI
      have hyA : y ∈ A := (Finset.mem_inter.mp hy).1
      have hyB : y ∈ B := (Finset.mem_inter.mp hy).2
      have hyS : y ∈ support L := Finset.mem_biUnion.mpr ⟨A, hIL hAI, hyA⟩
      exact ⟨⟨y, hyS⟩, Finset.mem_inter.mpr ⟨by simp [dropSet, hyA], by simp [dropSet, hyB]⟩⟩
    obtain ⟨U, hI'U, hUup, hUSD⟩ := exists_selfDual_upset_superset I' hI'int
    have h1 := trace_lower_bound U L' hUup hUSD hL'her
    have h2 := trace_upper_bound U L' hUSD
    have hI'le : I'.card ≤ (U ∩ L').card :=
      Finset.card_le_card (Finset.subset_inter hI'U hI'L')
    have hcard_le : I'.card ≤ maxStarSize Finset.univ L' := by
      have hr : (I'.card : ℝ) ≤ (maxStarSize Finset.univ L' : ℝ) :=
        le_trans (Nat.cast_le.mpr hI'le) (le_trans h1 h2)
      exact_mod_cast hr
    have hIcard : I'.card = I.card :=
      Finset.card_image_of_injOn (hdrop_inj.mono (Finset.coe_subset.mpr hIL))
    have hstar_eq : ∀ w : W, (starAt L' w).card = (starAt L w.1).card := by
      intro w
      have hset : starAt L' w = (starAt L w.1).image dropSet := by
        ext A'
        simp only [starAt, L', Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨A, hAL, rfl⟩, hwA⟩
          refine ⟨A, ⟨hAL, (Finset.mem_filter.mp hwA).2⟩, rfl⟩
        · rintro ⟨A, ⟨hAL, hwA⟩, rfl⟩
          exact ⟨⟨A, hAL, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwA⟩⟩
      rw [hset]
      exact Finset.card_image_of_injOn
        (hdrop_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    have hmax_le : maxStarSize Finset.univ L' ≤ maxStarSize (support L) L := by
      unfold maxStarSize
      refine Finset.sup_le fun w _ => ?_
      rw [hstar_eq w]
      exact Finset.le_sup (f := fun x => (starAt L x).card) w.2
    omega

/-- Complete proof of **Lemma 2.1** matching `SpecGate.Lemma2_1_TraceStmt`. -/
theorem lemma2_1_trace : Lemma2_1_TraceStmt.{u} := by
  refine ⟨?_, ?_⟩
  · intro V _ _ _ U L hU hSD hL
    exact ⟨trace_lower_bound U L hU hSD hL, trace_upper_bound U L hSD⟩
  · intro V inst L I hL hIL hI
    exact @chvatal_downset V inst L I hL hIL hI

end HereditaryEKR.WalshTrace

import Jacobson.EffectiveSupportFinite
import Jacobson.EffectiveSupportIntegral
import Mathlib.Probability.Independence.Integration

open scoped BigOperators

namespace Jacobson.EffectiveSupport.Sampling

open MeasureTheory Finset

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [DecidableEq I] in
theorem pairAverage_eq_pair_sum (f : I → I → ℝ) :
    pairAverage f = (∑ p : I × I, f p.1 p.2)/(Fintype.card I : ℝ)^2 := by
  rw [Fintype.sum_prod_type]
  unfold pairAverage average
  rw [pow_two, ← div_div]
  congr 1
  simp only [div_eq_mul_inv, Finset.sum_mul]

private noncomputable def overlap (p q : I × I) : ℝ :=
  flag (p.1 = q.1) + flag (p.1 = q.2) + flag (p.2 = q.1) + flag (p.2 = q.2)

omit [Fintype I] in
private theorem overlap_nonneg (p q : I × I) : 0 ≤ overlap p q :=
  add_nonneg (add_nonneg (add_nonneg (flag_nonneg _) (flag_nonneg _)) (flag_nonneg _)) (flag_nonneg _)

omit [Fintype I] in
private theorem one_le_overlap {p q : I × I}
    (h : p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) :
    1 ≤ overlap p q := by
  rcases h with h | h | h | h
  all_goals
    unfold overlap
    simp only [show flag _ = (1:ℝ) from if_pos h]
    linarith only [flag_nonneg (p.1 = q.1), flag_nonneg (p.1 = q.2),
      flag_nonneg (p.2 = q.1), flag_nonneg (p.2 = q.2)]

private theorem total_overlap :
    (∑ p : I × I, ∑ q : I × I, overlap p q) = 4*(Fintype.card I : ℝ)^3 := by
  have hOne (i : I) : (∑ j : I, flag (i = j)) = 1 := by simp [flag]
  have hFirst (i : I) : (∑ p : I × I, flag (i = p.1)) = Fintype.card I := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [hOne]
  have hSecond (i : I) : (∑ p : I × I, flag (i = p.2)) = Fintype.card I := by
    rw [Fintype.sum_prod_type]
    simp [hOne]
  have hRow (p : I × I) : (∑ q : I × I, overlap p q) = 4*(Fintype.card I : ℝ) := by
    simp only [overlap, Finset.sum_add_distrib, hFirst, hSecond]
    ring
  simp only [hRow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  ring

omit [Fintype I] [DecidableEq I] in
private theorem integrable_pair_product (X : I → I → Ω → ℝ)
    (hMeas : ∀ i j, Measurable (X i j)) (hBound : ∀ i j ω, |X i j ω| ≤ 1)
    (p q : I × I) :
    Integrable (fun ω => X p.1 p.2 ω * X q.1 q.2 ω) μ := by
  apply (integrable_const (1:ℝ)).mono' ((hMeas p.1 p.2).mul (hMeas q.1 q.2)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    change |X p.1 p.2 x * X q.1 q.2 x| ≤ 1
    simpa only [abs_mul, mul_one] using
      (mul_le_mul (hBound p.1 p.2 x) (hBound q.1 q.2 x) (abs_nonneg _) zero_le_one)

/-- In the square of the centered ordered-pair mean, only pairs of terms
sharing one or more endpoints can contribute to the integral. -/
theorem squared_pair_average_bound [Nonempty I] (X : I → I → Ω → ℝ)
    (hMeas : ∀ i j, Measurable (X i j))
    (hBound : ∀ i j ω, |X i j ω| ≤ 1)
    (hZero : ∀ i j k l, i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      (∫ ω, X i j ω * X k l ω ∂μ) = 0) :
    Integrable (fun ω => (pairAverage (fun i j => X i j ω))^2) μ ∧
      (∫ ω, (pairAverage (fun i j => X i j ω))^2 ∂μ) ≤ 4/(Fintype.card I : ℝ) := by
  let kernel (p q : I × I) (ω : Ω) := X p.1 p.2 ω * X q.1 q.2 ω
  have hint (p q : I × I) : Integrable (kernel p q) μ := integrable_pair_product μ X hMeas hBound p q
  have hsumInt (p : I × I) : Integrable (fun ω => ∑ q, kernel p q ω) μ :=
    integrable_finsetSum _ fun q _ => hint p q
  have htwoInt : Integrable (fun ω => ∑ p, ∑ q, kernel p q ω) μ :=
    integrable_finsetSum _ fun p _ => hsumInt p
  have hExp (ω : Ω) : (pairAverage (fun i j => X i j ω))^2 =
      (∑ p, ∑ q, kernel p q ω)/(Fintype.card I : ℝ)^4 := by
    rw [pairAverage_eq_pair_sum, div_pow, ← pow_mul]
    norm_num
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum, kernel]
    rw [Finset.sum_comm]
  simp only [hExp]
  refine ⟨htwoInt.div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ (fun p _ => hsumInt p)]
  simp_rw [integral_finsetSum _ (fun q _ => hint _ q)]
  have hupper (p q : I × I) : (∫ ω, kernel p q ω ∂μ) ≤ overlap p q := by
    by_cases h : p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2
    · have hpoint (ω : Ω) : kernel p q ω ≤ 1 := by
        unfold kernel
        calc
          _ ≤ |X p.1 p.2 ω * X q.1 q.2 ω| := le_abs_self _
          _ ≤ _ := by rw [abs_mul]; nlinarith only
            [mul_le_mul (hBound p.1 p.2 ω) (hBound q.1 q.2 ω) (abs_nonneg _) zero_le_one]
      have hh := integral_mono (hint p q) (integrable_const (1:ℝ)) hpoint
      simp [integral_const, Measure.real] at hh
      exact hh.trans (one_le_overlap h)
    · simp only [not_or] at h
      have h0 : (∫ ω, kernel p q ω ∂μ) = 0 := hZero _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2
      rw [h0]
      exact overlap_nonneg p q
  have hc : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  calc
    _ ≤ (∑ p : I × I, ∑ q : I × I, overlap p q)/(Fintype.card I : ℝ)^4 :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hupper p q) (by positivity)
    _ = _ := by rw [total_overlap]; field_simp

/-- A single realization achieves all finitely many error bounds while
also satisfying any almost-sure validity property. -/
theorem exists_accurate_sample [Nonempty I] [Fintype J] [Nonempty J]
    (X : J → I → I → Ω → ℝ)
    (hMeas : ∀ a i j, Measurable (X a i j))
    (hBound : ∀ a i j ω, |X a i j ω| ≤ 1)
    (hZero : ∀ a i j k l, i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      (∫ ω, X a i j ω * X a k l ω ∂μ) = 0)
    {P : Ω → Prop} (hP : ∀ᵐ ω ∂μ, P ω) :
    ∃ ω, P ω ∧ ∀ a, |pairAverage (fun i j => X a i j ω)| ≤
      √(8*(Fintype.card J : ℝ)/(Fintype.card I : ℝ)) := by
  let err (a : J) (ω : Ω) : ℝ := (pairAverage (fun i j => X a i j ω))^2
  let score (ω : Ω) : ℝ := ∑ a, err a ω
  let D : ℝ := (Fintype.card J : ℝ)/(Fintype.card I : ℝ)
  have hD : 0 < D := div_pos (by exact_mod_cast Fintype.card_pos (α := J))
    (by exact_mod_cast Fintype.card_pos (α := I))
  have hb (a : J) := squared_pair_average_bound μ (X a) (hMeas a) (hBound a) (hZero a)
  have hi : Integrable score μ := integrable_finsetSum _ fun a _ => (hb a).1
  have hsum : (∫ ω, score ω ∂μ) ≤ 4*D := by
    unfold score D
    rw [integral_finsetSum _ (fun a _ => (hb a).1)]
    calc
      _ ≤ ∑ _a : J, 4/(Fintype.card I : ℝ) := Finset.sum_le_sum fun a _ => (hb a).2
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hgood : ∃ ω, P ω ∧ score ω ≤ 8*D := by
    by_contra hn
    have hlarge : ∀ᵐ ω ∂μ, 8*D ≤ score ω := hP.mono fun ω hp =>
      le_of_not_ge fun h => hn ⟨ω,hp,h⟩
    have hInt := integral_mono_ae (integrable_const (8*D)) hi hlarge
    simp [integral_const, Measure.real] at hInt
    linarith only [hInt,hD,hsum]
  obtain ⟨ω,hω,hscore⟩ := hgood
  refine ⟨ω,hω,fun a => ?_⟩
  have hsmall : err a ω ≤ score ω :=
    Finset.single_le_sum (f := fun a => err a ω) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  rw [show 8*(Fintype.card J : ℝ)/(Fintype.card I : ℝ) = 8*D by unfold D; ring]
  apply (Real.le_sqrt (abs_nonneg _) (by positivity)).2
  rw [sq_abs]
  exact hsmall.trans hscore

#print axioms squared_pair_average_bound
#print axioms exists_accurate_sample

end Jacobson.EffectiveSupport.Sampling

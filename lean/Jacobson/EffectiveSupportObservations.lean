import Jacobson.EffectiveSupportSampler
import Jacobson.EffectiveSupportConcentration

namespace Jacobson.EffectiveSupport.Sampling

open MeasureTheory
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A bounded Borel edge test need not be continuous. -/
structure EdgeObservation (Ω : Type*) [MeasurableSpace Ω] where
  test : Ω × Ω × Ω → ℝ
  measurable : Measurable test
  bounded : ∀ x, 0 ≤ test x ∧ test x ≤ 1

namespace EdgeObservation

variable (f : EdgeObservation Ω)
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

noncomputable def mean : ℝ :=
  ∫ x : Fin 3 → Ω, f.test (tripleSeed x) ∂seedLaw μ (Fin 3)

theorem mean_bounded : 0 ≤ f.mean μ ∧ f.mean μ ≤ 1 := by
  have hi : Integrable (fun x : Fin 3 → Ω => f.test (tripleSeed x)) (seedLaw μ (Fin 3)) :=
    TightWeights.integrable_bounded (f.measurable.comp measurable_tripleSeed)
      (Filter.Eventually.of_forall fun x => f.bounded _)
  refine ⟨integral_nonneg (fun x => (f.bounded (tripleSeed x)).1), ?_⟩
  have h := integral_mono hi (integrable_const (1:ℝ)) (fun x => (f.bounded (tripleSeed x)).2)
  simpa [mean, Measure.real] using h

noncomputable def centeredTest (x : Fin 3 → Ω) : ℝ :=
  f.test (tripleSeed x) - f.mean μ

omit [IsProbabilityMeasure μ] in
theorem centeredTest_measurable : Measurable (f.centeredTest μ) :=
  (f.measurable.comp measurable_tripleSeed).sub_const _

theorem centeredTest_integral : (∫ x, f.centeredTest μ x ∂seedLaw μ (Fin 3)) = 0 := by
  have hi : Integrable (fun x : Fin 3 → Ω => f.test (tripleSeed x)) (seedLaw μ (Fin 3)) :=
    TightWeights.integrable_bounded (f.measurable.comp measurable_tripleSeed)
      (Filter.Eventually.of_forall fun x => f.bounded _)
  unfold centeredTest
  rw [integral_sub hi (integrable_const _)]
  simp [mean, Measure.real]

variable {V : Type*} [LinearOrder V] [Fintype V]

noncomputable def centeredEdge (i j : V) (x : SeedIndex V → Ω) : ℝ :=
  if i = j then 0 else f.centeredTest μ (fun a => x (edgeSlots i j a))

omit [IsProbabilityMeasure μ] [Fintype V] in
theorem centeredEdge_measurable (i j : V) : Measurable (f.centeredEdge μ i j) := by
  change Measurable (fun x : SeedIndex V → Ω => f.centeredEdge μ i j x)
  by_cases h : i = j
  · simpa only [centeredEdge, if_pos h] using measurable_const (a := (0:ℝ))
  · simp only [centeredEdge, if_neg h]
    exact (f.centeredTest_measurable μ).comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)

omit [Fintype V] in
theorem centeredEdge_bound (i j : V) (x : SeedIndex V → Ω) : |f.centeredEdge μ i j x| ≤ 1 := by
  by_cases h : i = j
  · simp [centeredEdge,h]
  · simp only [centeredEdge, if_neg h, centeredTest]
    have hmean := f.mean_bounded μ
    have htest := f.bounded (tripleSeed fun a => x (edgeSlots i j a))
    exact abs_le.mpr ⟨by linarith only [hmean.2,htest.1],by linarith only [hmean.1,htest.2]⟩

theorem centeredEdge_disjoint (i j k l : V)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    (∫ x, f.centeredEdge μ i j x * f.centeredEdge μ k l x ∂seedLaw μ (SeedIndex V)) = 0 := by
  by_cases hij : i = j
  · simp [centeredEdge,hij]
  by_cases hkl : k = l
  · simp [centeredEdge,hkl]
  simp only [centeredEdge, if_neg hij, if_neg hkl]
  rw [integral_disjoint_coordinates μ _ _ (edgeSlots_injective hij) (edgeSlots_injective hkl)
    (edgeSlots_disjoint hik hil hjk hjl) _ _ (f.centeredTest_measurable μ) (f.centeredTest_measurable μ)]
  rw [f.centeredTest_integral μ, zero_mul]

noncomputable def offDiagonalMean (x : SeedIndex V → Ω) : ℝ :=
  pairAverage (fun i j => if i = j then 0 else f.test (edgeSeed i j x))

end EdgeObservation

private theorem pairAverage_const_mul {V : Type*} [Fintype V] (c : ℝ) (g : V → V → ℝ) :
    pairAverage (fun i j => c*g i j) = c*pairAverage g := by
  unfold pairAverage average
  simp only [← Finset.mul_sum, mul_div_assoc]

private theorem pairAverage_const {V : Type*} [Fintype V] [Nonempty V] (c : ℝ) :
    pairAverage (fun _ _ : V => c) = c := by
  have h := pairAverage_const_mul c (fun _ _ : V => 1)
  simpa [pairAverage] using h

private theorem pairAverage_sub {V : Type*} [Fintype V] (f g : V → V → ℝ) :
    pairAverage (fun i j => f i j-g i j) = pairAverage f - pairAverage g := by
  simp only [pairAverage, average, Finset.sum_sub_distrib, sub_div]

namespace EdgeObservation

variable (f : EdgeObservation Ω)
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {V : Type*} [LinearOrder V] [Fintype V] [Nonempty V]

theorem offDiagonalMean_error (x : SeedIndex V → Ω) {E : ℝ}
    (hE : |pairAverage (fun i j => f.centeredEdge μ i j x)| ≤ E) :
    |f.offDiagonalMean x-f.mean μ| ≤ E+loopDensity V := by
  have hp (i j : V) : (if i = j then 0 else f.test (edgeSeed i j x)) =
      f.centeredEdge μ i j x + (f.mean μ-f.mean μ*flag (i = j)) := by
    by_cases h : i = j
    · simp [centeredEdge,flag,h]
    · simp [centeredEdge,flag,h,centeredTest,edgeSeed]
  have hsum : f.offDiagonalMean x-f.mean μ =
      pairAverage (fun i j => f.centeredEdge μ i j x)-f.mean μ*loopDensity V := by
    unfold offDiagonalMean
    simp only [hp, pairAverage_add, pairAverage_sub, pairAverage_const_mul, pairAverage_diag,
      pairAverage_const]
    ring
  rw [hsum]
  have hloop : 0 ≤ loopDensity V := by unfold loopDensity; positivity
  have hproduct : |f.mean μ*loopDensity V| ≤ loopDensity V := by
    rw [abs_of_nonneg (mul_nonneg (f.mean_bounded μ).1 hloop)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (f.mean_bounded μ).2 hloop
  exact (abs_sub _ _).trans (add_le_add hE hproduct)

end EdgeObservation

theorem exists_observations_close {V J : Type*} [LinearOrder V] [Fintype V] [Nonempty V]
    [Fintype J] [Nonempty J] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : J → EdgeObservation Ω) {P : (SeedIndex V → Ω) → Prop}
    (hP : ∀ᵐ x ∂seedLaw μ (SeedIndex V), P x) :
    ∃ x, P x ∧ ∀ a, |(f a).offDiagonalMean x-(f a).mean μ| ≤
      √(8*(Fintype.card J : ℝ)/(Fintype.card V : ℝ))+loopDensity V := by
  obtain ⟨x,hx,hE⟩ := exists_accurate_sample (seedLaw μ (SeedIndex V))
    (fun a => (f a).centeredEdge μ) (fun a => (f a).centeredEdge_measurable μ)
    (fun a => (f a).centeredEdge_bound μ) (fun a => (f a).centeredEdge_disjoint μ) hP
  exact ⟨x,hx,fun a => (f a).offDiagonalMean_error μ x (hE a)⟩

#print axioms EdgeObservation.centeredEdge_disjoint
#print axioms exists_observations_close

end Jacobson.EffectiveSupport.Sampling

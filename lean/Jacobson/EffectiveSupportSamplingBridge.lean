import Jacobson.EffectiveSupportObservations
import Jacobson.EffectiveSupportExclusion
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace Jacobson.EffectiveSupport.Sampling

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ}
variable {color : Ω × Ω × Ω → Bool} {weight : Ω × Ω × Ω → ℝ}

noncomputable def colorWeightLaw (μ : Measure Ω)
    (color : Ω × Ω × Ω → Bool) (weight : Ω × Ω × Ω → ℝ) (c : Bool) : Measure ℝ :=
  ((seedLaw μ (Fin 3)).restrict {x | color (tripleSeed x) = c}).map (fun x => weight (tripleSeed x))

instance (c : Bool) : IsFiniteMeasure (colorWeightLaw μ color weight c) := by
  unfold colorWeightLaw
  infer_instance

namespace FeasibleDecoratedModel

variable (M : FeasibleDecoratedModel μ q color weight)

noncomputable def coloredObservation (c : Bool) (test : ℝ → ℝ) (ht : Measurable test)
    (hb : ∀ a, 0 ≤ a → a ≤ 1 → 0 ≤ test a ∧ test a ≤ 1) : EdgeObservation Ω where
  test x := if color x = c then test (weight x) else 0
  measurable := Measurable.ite (measurableSet_eq_fun M.color_measurable measurable_const)
    (ht.comp M.weight_measurable) measurable_const
  bounded x := by
    split
    · exact hb _ (M.weight_bound x).1 (M.weight_bound x).2
    · norm_num

omit [IsProbabilityMeasure μ] in
theorem coloredObservation_mean (c : Bool) (test : ℝ → ℝ) (ht : Measurable test)
    (hb : ∀ a, 0 ≤ a → a ≤ 1 → 0 ≤ test a ∧ test a ≤ 1) :
    (M.coloredObservation c test ht hb).mean μ = ∫ w, test w ∂colorWeightLaw μ color weight c := by
  have hs : MeasurableSet {x : Fin 3 → Ω | color (tripleSeed x) = c} :=
    measurableSet_eq_fun (M.color_measurable.comp measurable_tripleSeed) measurable_const
  have hw : AEMeasurable (fun x : Fin 3 → Ω => weight (tripleSeed x))
      ((seedLaw μ (Fin 3)).restrict {x : Fin 3 → Ω | color (tripleSeed x) = c}) :=
    (M.weight_measurable.comp measurable_tripleSeed).aemeasurable
  unfold EdgeObservation.mean colorWeightLaw
  rw [integral_map hw ht.aestronglyMeasurable, ← integral_indicator hs]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : color (tripleSeed x) = c <;> simp [coloredObservation, Set.indicator, hx]

noncomputable def highObservation (c : Bool) : EdgeObservation Ω :=
  M.coloredObservation c high (TightWeights.measurable_high measurable_id) (by
    intro a _ _
    unfold high
    split <;> norm_num)

noncomputable def supportObservation (hq : q < 1) : EdgeObservation Ω :=
  M.coloredObservation true (clipped (1-q)) (TightWeights.measurable_clipped measurable_id _) (by
    intro a ha _
    exact ⟨le_min (div_nonneg ha (sub_nonneg.mpr hq.le)) zero_le_one, min_le_right _ _⟩)

theorem highObservation_mean (c : Bool) :
    (M.highObservation c).mean μ = ∫ w, high w ∂colorWeightLaw μ color weight c :=
  M.coloredObservation_mean c high _ _

theorem supportObservation_mean (hq : q < 1) :
    (M.supportObservation hq).mean μ = ∫ w, clipped (1-q) w ∂colorWeightLaw μ color weight true :=
  M.coloredObservation_mean _ _ _ _

private noncomputable def testFamily (hq : q < 1) (i : Fin 3) : EdgeObservation Ω :=
  if i = 0 then M.highObservation false
  else if i = 1 then M.highObservation true
  else M.supportObservation hq

omit [IsProbabilityMeasure μ] in
private theorem highRed_of_draw {V : Type*} [LinearOrder V] [Fintype V]
    {x : SeedIndex V → Ω} (hx : ValidDraw q color weight x) :
    (M.cover_of_draw hx).highRedDensity = (M.highObservation false).offDiagonalMean x := by
  unfold FiniteCover.highRedDensity EdgeObservation.offDiagonalMean
  congr 1
  funext u v
  by_cases hd : u = v
  · simp [FiniteCover.highRed, flag, hd]
  · by_cases hc : color (edgeSeed u v x) = false
    · simp [FiniteCover.highRed, flag, highObservation, coloredObservation, cover_of_draw, hd, hc, high]
    · simp [FiniteCover.highRed, flag, highObservation, coloredObservation, cover_of_draw, hd, hc]

omit [IsProbabilityMeasure μ] in
private theorem highBlue_of_draw {V : Type*} [LinearOrder V] [Fintype V]
    {x : SeedIndex V → Ω} (hx : ValidDraw q color weight x) :
    (M.cover_of_draw hx).highBlueDensity = (M.highObservation true).offDiagonalMean x := by
  unfold FiniteCover.highBlueDensity EdgeObservation.offDiagonalMean
  congr 1
  funext u v
  by_cases hd : u = v
  · simp [FiniteCover.highBlue, flag, hd]
  · by_cases hc : color (edgeSeed u v x) = true
    · simp [FiniteCover.highBlue, flag, highObservation, coloredObservation, cover_of_draw, hd, hc, high]
    · simp [FiniteCover.highBlue, flag, highObservation, coloredObservation, cover_of_draw, hd, hc]

omit [IsProbabilityMeasure μ] in
private theorem support_of_draw {V : Type*} [LinearOrder V] [Fintype V] (hq : q < 1)
    {x : SeedIndex V → Ω} (hx : ValidDraw q color weight x) :
    (M.cover_of_draw hx).supportDensity q = (M.supportObservation hq).offDiagonalMean x := by
  unfold FiniteCover.supportDensity EdgeObservation.offDiagonalMean
  congr 1
  funext u v
  by_cases hd : u = v
  · simp [FiniteCover.blueSupport, hd]
  · simp [FiniteCover.blueSupport, supportObservation, coloredObservation, cover_of_draw, hd]

include M

/-- One valid sample realizes all three edge statistics simultaneously. -/
theorem exists_close_capped_cover {V : Type*} [LinearOrder V] [Fintype V] [Nonempty V]
    (hq : q < 1) :
    ∃ G : FiniteCover V,
      (∀ u v, u ≠ v → G.color u v = true → G.weight u v ≤ q) ∧
      |G.highRedDensity-(∫ w, high w ∂colorWeightLaw μ color weight false)| ≤
        √(24/(Fintype.card V : ℝ))+loopDensity V ∧
      |G.highBlueDensity-(∫ w, high w ∂colorWeightLaw μ color weight true)| ≤
        √(24/(Fintype.card V : ℝ))+loopDensity V ∧
      |G.supportDensity q-(∫ w, clipped (1-q) w ∂colorWeightLaw μ color weight true)| ≤
        √(24/(Fintype.card V : ℝ))+loopDensity V := by
  obtain ⟨x,hx,he⟩ := exists_observations_close μ (M.testFamily hq) (M.draw_valid (V := V))
  have h24 : (8:ℝ)*(Fintype.card (Fin 3) : ℝ) = 24 := by norm_num
  rw [h24] at he
  refine ⟨M.cover_of_draw hx,hx.cap,?_,?_,?_⟩
  · rw [M.highRed_of_draw hx, ← M.highObservation_mean false]
    simpa [testFamily] using he (0 : Fin 3)
  · rw [M.highBlue_of_draw hx, ← M.highObservation_mean true]
    simpa [testFamily] using he (1 : Fin 3)
  · rw [M.support_of_draw hq hx, ← M.supportObservation_mean hq]
    simpa [testFamily] using he (2 : Fin 3)

/-- Samples with unbounded order exist without any continuity assumption
on the high-weight indicator or a preselected approximate sample. -/
theorem exists_capped_samples (hq : q < 1) :
    Nonempty (CappedSamples q (∫ w, high w ∂colorWeightLaw μ color weight false)
      (∫ w, high w ∂colorWeightLaw μ color weight true)
      (∫ w, clipped (1-q) w ∂colorWeightLaw μ color weight true) (fun n => Fin (n+1))) := by
  choose G hcap hred hblue hs using fun n : ℕ => M.exists_close_capped_cover (V := Fin (n+1)) hq
  have hg : Tendsto (fun n : ℕ => Fintype.card (Fin (n+1))) atTop atTop := by
    simp only [Fintype.card_fin]
    exact (show StrictMono (fun n : ℕ => n+1) from fun _ _ h => Nat.add_lt_add_right h 1).tendsto_atTop
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hLoop : Tendsto (fun n : ℕ => loopDensity (Fin (n+1))) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => (Fintype.card (Fin (n+1)) : ℝ)⁻¹) atTop (𝓝 0) :=
      hInv.comp (hCast.comp hg)
    simpa only [loopDensity, one_div] using hh
  have hrate : Tendsto (fun n : ℕ => √(24/(Fintype.card (Fin (n+1)) : ℝ))+
        loopDensity (Fin (n+1))) atTop (𝓝 0) := by
    simpa only [loopDensity, div_eq_mul_inv, one_mul, mul_zero, Real.sqrt_zero, add_zero] using
      ((hLoop.const_mul 24).sqrt.add hLoop)
  have hconv {m : ℝ} {f : ℕ → ℝ} (h : ∀ n, |f n-m| ≤
      √(24/(Fintype.card (Fin (n+1)) : ℝ))+loopDensity (Fin (n+1))) :
      Tendsto f atTop (𝓝 m) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    simp only [Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) h hrate
  exact ⟨⟨G,hcap,hg,hconv hred,hconv hblue,hconv hs⟩⟩

end FeasibleDecoratedModel

#print axioms FeasibleDecoratedModel.exists_close_capped_cover
#print axioms FeasibleDecoratedModel.exists_capped_samples

end Jacobson.EffectiveSupport.Sampling

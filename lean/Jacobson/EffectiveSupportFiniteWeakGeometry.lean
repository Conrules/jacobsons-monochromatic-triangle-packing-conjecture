import Jacobson.EffectiveSupportThresholdLimit
import Jacobson.EffectiveSupportExclusion

namespace Jacobson.EffectiveSupport.Sampling

open Filter MeasureTheory
open Jacobson.WeightLimits FiniteCoverStatistics
open scoped Topology

theorem edgeMeasure_integral (ν : FiniteMeasure Weight) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂Compact.edgeMeasure ν) = ∫ w : Weight, f (w:ℝ) ∂(ν : Measure Weight) :=
  integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable

private theorem pairAverage_const {V : Type*} [Fintype V] [Nonempty V] (r : ℝ) :
    pairAverage (fun _ _ : V => r) = r := by
  have h (r : ℝ) : average (fun _ : V => r) = r := by
    have hn : (Fintype.card V : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := V)).ne'
    simp [average,nsmul_eq_mul,hn]
  simp only [pairAverage,h]

private theorem abs_pairAverage_sub_le {V : Type*} [Fintype V] [Nonempty V]
    (f g : V → V → ℝ) {d : ℝ} (h : ∀ u v, |f u v-g u v| ≤ d) :
    |pairAverage f-pairAverage g| ≤ d := by
  apply abs_le.2
  constructor
  · have hp : pairAverage g ≤ pairAverage (fun u v => f u v+d) := by
      apply pairAverage_mono
      intro u v
      linarith only [(abs_le.mp (h u v)).1]
    rw [pairAverage_add, pairAverage_const] at hp
    linarith only [hp]
  · have hp : pairAverage f ≤ pairAverage (fun u v => g u v+d) := by
      apply pairAverage_mono
      intro u v
      linarith only [(abs_le.mp (h u v)).2]
    rw [pairAverage_add, pairAverage_const] at hp
    linarith only [hp]

section Covers

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem raised_high_eq_integral
    (G : FiniteCover V) {q d : ℝ} (hq : 1/2 ≤ q) (hq₁ : q ≤ 1) (hd : 0 ≤ d)
    (hcap : ∀ u v, u ≠ v → G.color u v = true → G.weight u v ≤ q+d) (c : Bool) :
    (if c then (G.raiseToCap hq hq₁ hd hcap).highBlueDensity
      else (G.raiseToCap hq hq₁ hd hcap).highRedDensity) =
      ∫ w, thresholdTest (1/3-d) w ∂(empiricalLaw G c : Measure Weight) := by
  rw [empiricalLaw_integral]
  let H := G.raiseToCap hq hq₁ hd hcap
  have he : (fun u v => flag (u ≠ v ∧ H.color u v = c ∧ 1/3 ≤ H.weight u v)) =
      fun u v => if u ≠ v ∧ G.color u v = c then flag (1/3-d ≤ G.weight u v) else 0 := by
    funext u v
    simp only [H, FiniteCover.raiseToCap_color, FiniteCover.raiseToCap_high_iff]
    by_cases h : u ≠ v ∧ G.color u v = c <;> simp [flag,← and_assoc,h]
  have he' := congrArg (pairAverage (V := V)) he
  cases c
  · change pairAverage (fun u v => flag (u ≠ v ∧ H.color u v = false ∧ 1/3 ≤ H.weight u v)) =
      pairAverage (fun u v => if u ≠ v ∧ G.color u v = false then flag (1/3-d ≤ G.weight u v) else 0)
    exact he'
  · change pairAverage (fun u v => flag (u ≠ v ∧ H.color u v = true ∧ 1/3 ≤ H.weight u v)) =
      pairAverage (fun u v => if u ≠ v ∧ G.color u v = true then flag (1/3-d ≤ G.weight u v) else 0)
    exact he'

private theorem support_eq_integral (G : FiniteCover V) (q : ℝ) :
    G.supportDensity q = ∫ w : Weight, clipped (1-q) (w:ℝ) ∂(empiricalLaw G true : Measure Weight) := by
  rw [empiricalLaw_integral]
  rfl

private theorem clipped_sub_le {d x y ε : ℝ} (hd : 0 < d) (h : |x-y| ≤ ε) :
    |clipped d x-clipped d y| ≤ ε/d := by
  unfold clipped
  apply (abs_min_sub_min_le_max (x/d) 1 (y/d) 1).trans
  rw [max_le_iff, sub_self, abs_zero, ← sub_div, abs_div, abs_of_pos hd]
  exact ⟨div_le_div_of_nonneg_right h hd.le, div_nonneg ((abs_nonneg _).trans h) hd.le⟩

variable [Nonempty V]

private theorem raised_support_close
    (G : FiniteCover V) {q d : ℝ} (hq : 1/2 ≤ q) (hq₁ : q < 1) (hd : 0 ≤ d)
    (hcap : ∀ u v, u ≠ v → G.color u v = true → G.weight u v ≤ q+d) :
    |(G.raiseToCap hq hq₁.le hd hcap).supportDensity q-G.supportDensity q| ≤ d/(1-q) := by
  unfold FiniteCover.supportDensity
  apply abs_pairAverage_sub_le
  intro u v
  unfold FiniteCover.blueSupport
  rw [FiniteCover.raiseToCap_color]
  split
  · rename_i h
    exact clipped_sub_le (sub_pos.mpr hq₁) (G.raiseToCap_weight_close hq hq₁.le hd hcap u v h.1)
  · simp [div_nonneg hd (sub_nonneg.mpr hq₁.le)]

end Covers

noncomputable def positiveShift (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

theorem positiveShift_pos (n : ℕ) : 0 < positiveShift n := by
  unfold positiveShift
  positivity

theorem positiveShift_tendsto : Tendsto positiveShift atTop (𝓝 0) := by
  have he : (fun n : ℕ => (n:ℝ)+1) = fun n => ((n+1:ℕ):ℝ) := by
    simp only [Nat.cast_add,Nat.cast_one]
  change Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0)
  rw [← Function.comp_def (fun x : ℝ => x⁻¹) (fun n : ℕ => (n:ℝ)+1), he]
  have hg : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    (show StrictMono (fun n : ℕ => n+1) from fun _ _ h => Nat.add_lt_add_right h 1).tendsto_atTop
  exact (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop.comp hg)

variable {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]

/-- Pass from one finite sequence with weakly convergent laws and a
limiting blue cap to exactly capped geometry samples. The two high
densities include atoms at weight one-third. -/
theorem exists_cappedSamples_of_weak
    (G : ∀ n, FiniteCover (V n)) {q : ℝ} (hq₀ : 1/2 ≤ q) (hq₁ : q < 1)
    (hg : Tendsto (fun n => Fintype.card (V n)) atTop atTop)
    (hcap : ∀ d > 0, ∀ᶠ n in atTop, ∀ u v : V n, u ≠ v →
      (G n).color u v = true → (G n).weight u v ≤ q+d)
    (ν : Bool → FiniteMeasure Weight)
    (hν : ∀ c, Tendsto (fun n => empiricalLaw (G n) c) atTop (𝓝 (ν c))) :
    ∃ φ : ℕ → ℕ, Nonempty (CappedSamples q (∫ x, high x ∂Compact.edgeMeasure (ν false))
      (∫ x, high x ∂Compact.edgeMeasure (ν true))
      (∫ x, clipped (1-q) x ∂Compact.edgeMeasure (ν true)) (fun n => V (φ n))) := by
  obtain ⟨φ,hφ,hc,hhigh⟩ := exists_shifted_threshold_subsequence hν (1/3)
    positiveShift_pos positiveShift_tendsto
    (fun k n => ∀ u v : V n, u ≠ v →
      (G n).color u v = true → (G n).weight u v ≤ q+positiveShift k)
    (fun k => hcap _ (positiveShift_pos k))
  let H (n : ℕ) : FiniteCover (V (φ n)) :=
    (G (φ n)).raiseToCap hq₀ hq₁.le (positiveShift_pos n).le (hc n)
  have hHighLim (c : Bool) : Tendsto (fun n =>
      if c then (H n).highBlueDensity else (H n).highRedDensity)
      atTop (𝓝 (∫ x, high x ∂Compact.edgeMeasure (ν c))) := by
    have he (n : ℕ) : (if c then (H n).highBlueDensity else (H n).highRedDensity) =
        ∫ w, thresholdTest (1/3-positiveShift n) w ∂(empiricalLaw (G (φ n)) c : Measure Weight) :=
      raised_high_eq_integral (G (φ n)) hq₀ hq₁.le (positiveShift_pos n).le (hc n) c
    have hm : Measurable high := TightWeights.measurable_high measurable_id
    rw [edgeMeasure_integral _ high hm, show
      (fun w : Weight => high (w:ℝ)) = thresholdTest (1/3) from rfl]
    simpa only [← he] using hhigh c
  refine ⟨φ,⟨⟨H,fun n u v _ h => (G (φ n)).raiseToCap_blue_le hq₀ hq₁.le
    (positiveShift_pos n).le (hc n) u v h,hg.comp hφ,?_ ,?_,?_⟩⟩⟩
  · simpa using hHighLim false
  · simpa using hHighLim true
  · let f : C(Weight,ℝ) := ⟨fun w => clipped (1-q) (w:ℝ),
      (continuous_subtype_val.div_const _).min continuous_const⟩
    have hlim := (FiniteMeasure.continuous_integral_continuousMap f).continuousAt.tendsto.comp
      ((hν true).comp hφ)
    change Tendsto (fun n => ∫ w : Weight, clipped (1-q) (w:ℝ)
      ∂(empiricalLaw (G (φ n)) true : Measure Weight)) atTop
      (𝓝 (∫ w : Weight, clipped (1-q) (w:ℝ) ∂(ν true : Measure Weight))) at hlim
    have hm : Measurable (clipped (1-q)) := TightWeights.measurable_clipped measurable_id _
    rw [edgeMeasure_integral _ _ hm]
    have ho : Tendsto (fun n => (G (φ n)).supportDensity q) atTop
        (𝓝 (∫ w : Weight, clipped (1-q) (w:ℝ) ∂(ν true : Measure Weight))) := by
      simpa only [support_eq_integral] using hlim
    have hdiff : Tendsto (fun n => (H n).supportDensity q-(G (φ n)).supportDensity q)
        atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.2
      refine squeeze_zero (g := fun n => positiveShift n/(1-q))
        (fun _ => norm_nonneg _) (fun n => ?_) ?_
      · rw [Real.norm_eq_abs]
        exact raised_support_close (G (φ n)) hq₀ hq₁ (positiveShift_pos n).le (hc n)
      · simpa only [zero_div] using positiveShift_tendsto.div_const (1-q)
    simpa only [sub_add_cancel, zero_add] using hdiff.add ho

/-- The weak limit of the off-diagonal blue laws retains the limiting
blue cap, independently of any threshold atoms. -/
theorem weak_blue_law_bounded
    (G : ∀ n, FiniteCover (V n)) {q : ℝ} (ν : FiniteMeasure Weight)
    (hν : Tendsto (fun n => empiricalLaw (G n) true) atTop (𝓝 ν))
    (hcap : ∀ d > 0, ∀ᶠ n in atTop, ∀ u v : V n, u ≠ v →
      (G n).color u v = true → (G n).weight u v ≤ q+d) :
    ∀ᵐ w ∂Compact.edgeMeasure ν, 0 ≤ w ∧ w ≤ q := by
  let f : C(Weight,ℝ) := ⟨fun w => max 0 ((w:ℝ)-q),
    continuous_const.max (continuous_subtype_val.sub continuous_const)⟩
  have hlim := (FiniteMeasure.continuous_integral_continuousMap f).continuousAt.tendsto.comp hν
  have hzero₁ : (∫ w, f w ∂(ν : Measure Weight)) ≤ 0 := by
    refine le_of_forall_pos_le_add fun d hd => ?_
    simp only [zero_add]
    apply le_of_tendsto hlim
    filter_upwards [hcap d hd] with n hn
    change (∫ w, f w ∂(empiricalLaw (G n) true : Measure Weight)) ≤ d
    rw [empiricalLaw_integral]
    rw [← pairAverage_const (V := V n) d]
    apply pairAverage_mono
    intro u v
    split
    · rename_i h
      change max 0 ((G n).weight u v-q) ≤ d
      apply max_le hd.le
      linarith only [hn u v h.1 h.2]
    · exact hd.le
  have hf₀ (w : Weight) : 0 ≤ f w := le_max_left _ _
  have hzero : (∫ w, f w ∂(ν : Measure Weight)) = 0 :=
    le_antisymm hzero₁ (integral_nonneg hf₀)
  have hf := f.continuous.integrable_of_hasCompactSupport
    (μ := (ν : Measure Weight)) (HasCompactSupport.of_compactSpace _)
  have hnull := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf₀) hf).mp hzero
  apply (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Icc).2
  filter_upwards [hnull] with w hw
  exact ⟨w.property.1,sub_nonpos.mp ((le_max_right 0 ((w:ℝ)-q)).trans_eq hw)⟩

theorem compact_edge_law_bounded (ν : FiniteMeasure Weight) :
    ∀ᵐ w ∂Compact.edgeMeasure ν, 0 ≤ w ∧ w ≤ 1 := by
  apply (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Icc).2
  exact Eventually.of_forall fun w => w.property

#print axioms exists_cappedSamples_of_weak
#print axioms weak_blue_law_bounded

end Jacobson.EffectiveSupport.Sampling

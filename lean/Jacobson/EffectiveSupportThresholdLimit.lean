import Jacobson.EffectiveSupportWeightAdjustment
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Jacobson.EffectiveSupport.Sampling

open Filter MeasureTheory
open Jacobson.WeightLimits
open scoped Topology

noncomputable def thresholdTest (a : ℝ) (w : Weight) : ℝ :=
  flag (a ≤ (w:ℝ))

private theorem thresholdTest_measurable (a : ℝ) : Measurable (thresholdTest a) := by
  unfold thresholdTest flag
  exact Measurable.ite (measurableSet_le measurable_const measurable_subtype_coe)
    measurable_const measurable_const

private theorem thresholdTest_integrable (a : ℝ) (ν : FiniteMeasure Weight) :
    Integrable (thresholdTest a) (ν : Measure Weight) := by
  apply (integrable_const (1:ℝ) : Integrable (fun _ : Weight => (1:ℝ)) (ν : Measure Weight)).mono'
    (thresholdTest_measurable a).aestronglyMeasurable
  filter_upwards with w
  unfold thresholdTest flag
  split <;> norm_num

private noncomputable def cutoff (a d k : ℝ) : C(Weight,ℝ) :=
  ⟨fun w => max 0 (min 1 (((w:ℝ)-a+k*d)/d)), by
    exact continuous_const.max (continuous_const.min
      (((continuous_subtype_val.sub continuous_const).add continuous_const).div_const _))⟩

private theorem cutoff_bounds (a d k : ℝ) (w : Weight) :
    0 ≤ cutoff a d k w ∧ cutoff a d k w ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

private theorem cutoff_zero {a d k : ℝ} {w : Weight}
    (hd : 0 < d) (hw : (w:ℝ)-a+k*d ≤ 0) : cutoff a d k w = 0 := by
  have h : ((w:ℝ)-a+k*d)/d ≤ 0 := div_nonpos_of_nonpos_of_nonneg hw hd.le
  exact max_eq_left (le_trans (min_le_right _ _) h)

private theorem cutoff_one {a d k : ℝ} {w : Weight}
    (hd : 0 < d) (hw : d ≤ (w:ℝ)-a+k*d) : cutoff a d k w = 1 := by
  have h : 1 ≤ ((w:ℝ)-a+k*d)/d := (le_div_iff₀ hd).2 (by simpa only [one_mul] using hw)
  change max (0:ℝ) (min 1 _) = 1
  rw [min_eq_left h, max_eq_right zero_le_one]

private theorem cutoff_lower (a : ℝ) {d : ℝ} (hd : 0 < d) (w : Weight) :
    cutoff a d 1 w ≤ thresholdTest (a-d) w := by
  by_cases h : a-d ≤ (w:ℝ)
  · simpa only [thresholdTest,flag,h,if_true] using (cutoff_bounds a d 1 w).2
  · simp only [thresholdTest,flag,h,if_false]
    rw [cutoff_zero hd (by linarith)]

private theorem cutoff_upper (a : ℝ) {d : ℝ} (hd : 0 < d) (w : Weight) :
    thresholdTest (a-d) w ≤ cutoff a d 2 w := by
  by_cases h : a-d ≤ (w:ℝ)
  · simp only [thresholdTest,flag,h,if_true]
    rw [cutoff_one hd (by linarith)]
  · simpa only [thresholdTest,flag,h,if_false] using (cutoff_bounds a d 2 w).1

private theorem cutoff_integral_tendsto (ν : FiniteMeasure Weight) {a k : ℝ}
    (hk : 1 ≤ k) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hlim : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, cutoff a (d n) k w ∂(ν : Measure Weight))
      atTop (𝓝 (∫ w, thresholdTest a w ∂(ν : Measure Weight))) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (cutoff a (d n) k).continuous.aestronglyMeasurable) (integrable_const _)
  · intro n
    exact Eventually.of_forall fun w =>
      (Real.norm_of_nonneg (cutoff_bounds a (d n) k w).1).trans_le (cutoff_bounds a (d n) k w).2
  · filter_upwards with w
    apply tendsto_const_nhds.congr'
    by_cases hw : a ≤ (w:ℝ)
    · exact Eventually.of_forall fun n =>
        (show thresholdTest a w = 1 by simp [thresholdTest,flag,hw]).trans
          (cutoff_one (hd n) (by nlinarith only [hw,hk,(hd n).le])).symm
    · have hk' : 0 < k := zero_lt_one.trans_le hk
      have hpos : 0 < (a-(w:ℝ))/k := div_pos (sub_pos.mpr (lt_of_not_ge hw)) hk'
      filter_upwards [hlim.eventually_lt tendsto_const_nhds hpos] with n hn
      have hprod := (lt_div_iff₀ hk').mp hn
      exact (show thresholdTest a w = 0 by simp [thresholdTest,flag,hw]).trans
        (cutoff_zero (hd n) (by linarith)).symm

/-- Each selected sample is taken from one common index. The moved
thresholds recover the closed threshold of the two weak limits,
including any atoms at the limiting threshold. -/
theorem exists_shifted_threshold_subsequence
    {ν : ℕ → Bool → FiniteMeasure Weight} {limit : Bool → FiniteMeasure Weight}
    (hν : ∀ c, Tendsto (fun n => ν n c) atTop (𝓝 (limit c)))
    (a : ℝ) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hlim : Tendsto d atTop (𝓝 0))
    (P : ℕ → ℕ → Prop) (hp : ∀ k, ∀ᶠ n in atTop, P k n) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ (∀ n, P n (φ n)) ∧
      ∀ c, Tendsto (fun n => ∫ w, thresholdTest (a-d n) w ∂(ν (φ n) c : Measure Weight))
        atTop (𝓝 (∫ w, thresholdTest a w ∂(limit c : Measure Weight))) := by
  let obs (v : FiniteMeasure Weight) (k : ℕ) (j : Fin 2) : ℝ :=
    ∫ w, cutoff a (d k) ((j.val:ℝ)+1) w ∂(v : Measure Weight)
  have hobs (k : ℕ) (c : Bool) (j : Fin 2) :
      Tendsto (fun n => obs (ν n c) k j) atTop (𝓝 (obs (limit c) k j)) :=
    (FiniteMeasure.continuous_integral_continuousMap (cutoff a (d k) ((j.val:ℝ)+1))).continuousAt.tendsto.comp
      (hν c)
  have he (k : ℕ) :
      ∀ᶠ n in atTop, ∀ c j, |obs (ν n c) k j - obs (limit c) k j| < d k := by
    apply Filter.eventually_all.mpr
    intro c
    apply Filter.eventually_all.mpr
    intro j
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.1 (hobs k c j) (d k) (hd k)
  have hselect (k : ℕ) :
      ∃ n, k ≤ n ∧ P k n ∧ ∀ c j, |obs (ν n c) k j - obs (limit c) k j| < d k :=
    ((eventually_ge_atTop k).and ((hp k).and (he k))).exists
  choose φ hφ hP herr using hselect
  refine ⟨φ,tendsto_atTop_mono hφ tendsto_id,hP,fun c => ?_⟩
  let target := ∫ w, thresholdTest a w ∂(limit c : Measure Weight)
  have href (j : Fin 2) : Tendsto (fun n => obs (limit c) n j) atTop (𝓝 target) :=
    cutoff_integral_tendsto (limit c) (by linarith only [Nat.cast_nonneg (α := ℝ) j.val]) hd hlim
  have htrial (j : Fin 2) : Tendsto (fun n => obs (ν (φ n) c) n j) atTop (𝓝 target) := by
    let diff (n : ℕ) := obs (ν (φ n) c) n j - obs (limit c) n j
    have hdiff : Tendsto diff atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
        simpa only [diff, Real.norm_eq_abs] using (herr n c j).le) hlim
    simpa only [diff, sub_add_cancel, zero_add] using hdiff.add (href j)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (htrial 0) (htrial 1)
  · intro n
    have hi := (cutoff a (d n) 1).continuous.integrable_of_hasCompactSupport
      (μ := (ν (φ n) c : Measure Weight)) (HasCompactSupport.of_compactSpace _)
    simpa [obs] using integral_mono hi (thresholdTest_integrable _ _) (cutoff_lower a (hd n))
  · intro n
    have hi := (cutoff a (d n) 2).continuous.integrable_of_hasCompactSupport
      (μ := (ν (φ n) c : Measure Weight)) (HasCompactSupport.of_compactSpace _)
    simpa [obs, show (1:ℝ)+1 = 2 by norm_num] using
      integral_mono (thresholdTest_integrable _ _) hi (cutoff_upper a (hd n))

#print axioms exists_shifted_threshold_subsequence

end Jacobson.EffectiveSupport.Sampling

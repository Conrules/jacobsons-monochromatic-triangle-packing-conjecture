import Jacobson.FiniteModel
import Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace Jacobson.EffectiveSupport

open Filter Set
open scoped Topology

private theorem attained_nonnegative {v : Variation.Fee} (hv : v ∈ FiniteModel.attainable) :
    0 ≤ v.1 ∧ 0 ≤ v.2 := by
  obtain ⟨A,_,M,rfl⟩ := hv
  exact ⟨M.fee_nonneg .red,M.fee_nonneg .blue⟩

private theorem attained_augment {v : Variation.Fee} (hv : v ∈ FiniteModel.attainable)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Variation.moreRed s v ∈ FiniteModel.attainable ∧
      Variation.moreBlue s v ∈ FiniteModel.attainable := by
  obtain ⟨A,_,M,rfl⟩ := hv
  exact ⟨⟨A ⊕ Unit,inferInstance,M.augment .red s hs hs',M.augment_red_fees s hs hs'⟩,
    ⟨A ⊕ Unit,inferInstance,M.augment .blue s hs hs',M.augment_blue_fees s hs hs'⟩⟩

private theorem cheaper_red_augmentation {a b s t δ : ℝ}
    (ht : 0 < t) (hδ : 0 < δ) (hs : 0 < s) (hs₁ : s < 1) (hsδ : s ≤ δ/4)
    (ha₀ : 0 ≤ a) (ha : a ≤ t-δ) (hb : b ≤ t+s*t/2) :
    max (Variation.moreRed s (a,b)).1 (Variation.moreRed s (a,b)).2 < t := by
  change max ((1-s)^2*a+s*(1-s)+s^2/3) ((1-s)^2*b) < t
  have hscale : (1-s)^2 ≤ 1-s := by
    nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hs₁.le)]
  have h₁ : (1-s)^2 ≤ 1 := hscale.trans (sub_le_self _ hs.le)
  have hA := mul_le_mul_of_nonneg_right h₁ ha₀
  have hBt : 0 ≤ t+s*t/2 := by
    linarith only [ht,mul_nonneg hs.le ht.le]
  apply max_lt_iff.mpr
  refine ⟨by nlinarith only [hA, ha, hsδ, hδ, sq_nonneg s], ?_⟩
  calc
    (1-s)^2*b ≤ (1-s)^2*(t+s*t/2) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ ≤ (1-s)*(t+s*t/2) := mul_le_mul_of_nonneg_right hscale hBt
    _ < t := by nlinarith only [mul_pos hs ht, mul_nonneg (sq_nonneg s) ht.le]

/-- If both fees are eventually at most the positive minimum (up to
vanishing error), neither fee can drop away from that minimum. The
augmentation turns such a drop in one fee into simultaneous improvement. -/
theorem fee_components_tendsto_at_global_floor (v : ℕ → Variation.Fee) {t : ℝ}
    (ht : 0 < t) (hV : ∀ n, v n ∈ FiniteModel.attainable)
    (hmin : ∀ x ∈ FiniteModel.attainable, t ≤ max x.1 x.2)
    (hu : ∀ ε > 0, ∀ᶠ n in atTop, (v n).1 ≤ t+ε ∧ (v n).2 ≤ t+ε) :
    Tendsto (fun n => (v n).1) atTop (𝓝 t) ∧ Tendsto (fun n => (v n).2) atTop (𝓝 t) := by
  have hevent (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, |(v n).1-t| < ε ∧ |(v n).2-t| < ε := by
    let s := min (1/2 : ℝ) (ε/4)
    have hs : 0 < s := lt_min (by norm_num) (by linarith)
    have hsδ : s ≤ ε/4 := min_le_right _ _
    have hs₁ : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let η := min (ε/2) (s*t/2)
    have hη : 0 < η := lt_min (by linarith) (by positivity)
    have hη₁ : η ≤ ε/2 := min_le_left _ _
    have hη₂ : η ≤ s*t/2 := min_le_right _ _
    filter_upwards [hu η hη] with n hn
    obtain ⟨ha₀,hb₀⟩ := attained_nonnegative (hV n)
    obtain ⟨hR,hB⟩ := attained_augment (hV n) hs.le hs₁.le
    have hRed : t-ε < (v n).1 := by
      by_contra! ha
      have hb : (v n).2 ≤ t+s*t/2 := by linarith only [hn.2,hη₂]
      exact (cheaper_red_augmentation ht hε hs hs₁ hsδ ha₀ ha hb).not_ge (hmin _ hR)
    have hBlue : t-ε < (v n).2 := by
      by_contra! hb
      have ha : (v n).1 ≤ t+s*t/2 := by linarith only [hn.1,hη₂]
      have he : max (Variation.moreBlue s (v n)).2 (Variation.moreBlue s (v n)).1 < t :=
        cheaper_red_augmentation ht hε hs hs₁ hsδ hb₀ hb ha
      rw [max_comm] at he
      exact he.not_ge (hmin _ hB)
    exact ⟨abs_lt.mpr ⟨by linarith only [hRed],by linarith only [hn.1,hη₁,hε]⟩,
      abs_lt.mpr ⟨by linarith only [hBlue],by linarith only [hn.2,hη₁,hε]⟩⟩
  refine ⟨Metric.tendsto_nhds.2 fun ε hε => ?_, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  · simpa only [Real.dist_eq] using (hevent ε hε).mono fun _ h => h.1
  · simpa only [Real.dist_eq] using (hevent ε hε).mono fun _ h => h.2

/-- When both original sampled fees converge to the global floor,
the two optimized finite cover fees converge to it as well. Therefore
the deficits between original fees and optimal packing values vanish. -/
theorem fee_deficits_tendsto_zero (original optimized : ℕ → Variation.Fee) {t : ℝ}
    (ht : 0 < t) (hopt : ∀ n, optimized n ∈ FiniteModel.attainable)
    (hmin : ∀ x ∈ FiniteModel.attainable, t ≤ max x.1 x.2)
    (hR : Tendsto (fun n => (original n).1) atTop (𝓝 t))
    (hB : Tendsto (fun n => (original n).2) atTop (𝓝 t))
    (hpay : ∀ n, (optimized n).1 ≤ (original n).1 ∧ (optimized n).2 ≤ (original n).2) :
    Tendsto (fun n => (original n).1-(optimized n).1) atTop (𝓝 0) ∧
      Tendsto (fun n => (original n).2-(optimized n).2) atTop (𝓝 0) := by
  have hu (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, (optimized n).1 ≤ t+ε ∧ (optimized n).2 ≤ t+ε := by
    have hT : t < t+ε := lt_add_of_pos_right t hε
    filter_upwards [hR.eventually_lt tendsto_const_nhds hT, hB.eventually_lt tendsto_const_nhds hT]
      with n hnR hnB
    exact ⟨(hpay n).1.trans hnR.le,(hpay n).2.trans hnB.le⟩
  obtain ⟨hr,hb⟩ := fee_components_tendsto_at_global_floor optimized ht hopt hmin hu
  simpa only [sub_self] using And.intro (hR.sub hr) (hB.sub hb)

#print axioms fee_components_tendsto_at_global_floor
#print axioms fee_deficits_tendsto_zero

end Jacobson.EffectiveSupport

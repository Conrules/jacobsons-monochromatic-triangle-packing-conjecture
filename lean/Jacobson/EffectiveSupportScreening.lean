
import Jacobson.EffectiveSupportFinite
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The random low-weight graph used before the five-part stability step.
A global threshold and a single cut are applied to the whole coloring. -/
namespace Jacobson.EffectiveSupport.Screening

open Finset Set MeasureTheory
open scoped BigOperators

noncomputable section

/-- Retention probability after averaging the cut, at a fixed threshold. -/
def retention (w a : ℝ) : ℝ :=
  (Ioo w (1/3:ℝ)).indicator (fun _ => (1:ℝ)) a +
    (Ioo 0 (min w (1-2*w))).indicator (fun _ => (1/2:ℝ)) a

def deletionBound (w : ℝ) : ℝ := w+2*w*(1-w)

private theorem indicator_integrable (a b c : ℝ) :
    Integrable ((Ioo a b).indicator fun _ => c) volume := by
  apply (integrable_indicator_iff measurableSet_Ioo).2
  apply integrableOn_const
  · rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  · exact enorm_ne_top

theorem retention_integrable (w : ℝ) : Integrable (retention w) volume :=
  (indicator_integrable _ _ _).add (indicator_integrable _ _ _)

private theorem integral_indicator_interval (a b c : ℝ) :
    (∫ x : ℝ, (Ioo a b).indicator (fun _ => c) x) = c*max (b-a) 0 := by
  rw [integral_indicator measurableSet_Ioo,integral_const,Measure.real,Measure.restrict_apply_univ,
    Real.volume_Ioo,ENNReal.toReal_ofReal']
  ring

theorem retention_integral (w : ℝ) :
    (∫ a : ℝ, retention w a) =
      max (1/3-w) 0+(1/2)*max (min w (1-2*w)) 0 := by
  unfold retention
  rw [integral_add (indicator_integrable _ _ _) (indicator_integrable _ _ _),
    integral_indicator_interval,integral_indicator_interval,one_mul,sub_zero]

theorem deletion_probability_bound {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) :
    1-deletionBound w ≤ 3*(∫ a : ℝ, retention w a) := by
  rw [retention_integral]
  unfold deletionBound
  by_cases h₁ : w ≤ 1/3
  · rw [min_eq_left (by linarith only [h₁] : w ≤ 1-2*w),
      max_eq_left hw.1, max_eq_left (by linarith only [h₁] : 0 ≤ 1/3-w)]
    nlinarith only [mul_nonneg hw.1 (by linarith only [h₁] : 0 ≤ 3/2-2*w)]
  · rw [max_eq_right (by linarith only [h₁] : 1/3-w ≤ 0),
      min_eq_right (by linarith only [h₁] : 1-2*w ≤ w)]
    by_cases h₂ : w ≤ 1/2
    · rw [max_eq_left (by linarith only [h₂] : 0 ≤ 1-2*w)]
      nlinarith only [mul_nonneg (by linarith only [h₂] : 0 ≤ 1/2-w)
        (by linarith only [hw.1] : 0 ≤ 1+2*w)]
    · rw [max_eq_right (by linarith only [h₂] : 1-2*w ≤ 0)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hw.2) (by linarith only [h₂] : 0 ≤ 2*w-1)]

variable {V : Type*} [DecidableEq V]

def selected (G : FiniteCover V) (a : ℝ) (cut : V → Bool) (x y : V) : Bool :=
  decide (x≠y ∧ (G.weight x y<a ∨
    (a<G.weight x y ∧ a<1-2*G.weight x y ∧ cut x≠cut y)))

theorem selected_symm (G : FiniteCover V) (a : ℝ) (cut : V → Bool) (x y : V) :
    selected G a cut x y = selected G a cut y x := by
  unfold selected
  rw [G.weight_symm y x]
  simp only [ne_comm (a := y), ne_comm (a := cut y)]

theorem selected_loopless (G : FiniteCover V) (a : ℝ) (cut : V → Bool) (x : V) :
    selected G a cut x x = false := by simp [selected]

theorem no_monochromatic_triangle (G : FiniteCover V) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) (1/3))
    (cut : V → Bool) (x y z : V)
    (hxy : selected G a cut x y = true) (hxz : selected G a cut x z = true)
    (hyz : selected G a cut y z = true) :
    ¬ (G.color x y = G.color x z ∧ G.color x y = G.color y z) := by
  simp only [selected,decide_eq_true_eq] at hxy hxz hyz
  rintro ⟨c₁,c₂⟩
  have h := G.triangle hxy.1 hxz.1 hyz.1 c₁ c₂
  have bound (w : ℝ) (b : Prop) :
      w<a ∨ (a<w ∧ a<1-2*w ∧ b) → w ≤ (1-a)/2 := by
    rintro (hl|⟨_,hmid,_⟩)
    · linarith only [hl,ha.2]
    · linarith only [hmid]
  have h₁ := bound _ _ hxy.2
  have h₂ := bound _ _ hxz.2
  have h₃ := bound _ _ hyz.2
  rcases hxy.2 with hxy'|⟨_,_,hxy'⟩
  · linarith only [h,hxy',h₂,h₃]
  rcases hxz.2 with hxz'|⟨_,_,hxz'⟩
  · linarith only [h,hxz',h₁,h₃]
  rcases hyz.2 with hyz'|⟨_,_,hyz'⟩
  · linarith only [h,hyz',h₁,h₂]
  cases hx : cut x <;> cases hy : cut y <;> cases hz : cut z <;>
    simp_all only [Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_true_eq_false, not_false_eq_true]


private theorem retention_middle {w a : ℝ} (ha : a ∈ Ioo (0:ℝ) (1/3)) :
    retention w a = if w<a then 1 else if a<w ∧ a<1-2*w then 1/2 else 0 := by
  unfold retention
  by_cases h : w<a
  · have h₁ : a ∈ Ioo w (1/3) := ⟨h,ha.2⟩
    have h₂ : a ∉ Ioo 0 (min w (1-2*w)) := fun h' => h.not_ge
      (lt_of_lt_of_le h'.2 (min_le_left ..)).le
    simp only [Set.indicator_of_mem h₁,Set.indicator_of_notMem h₂,if_pos h,add_zero]
  · have h₁ : a ∉ Ioo w (1/3) := fun hc => h hc.1
    by_cases hm : a<w ∧ a<1-2*w
    · have h₂ : a ∈ Ioo 0 (min w (1-2*w)) := ⟨ha.1,lt_min hm.1 hm.2⟩
      simp only [Set.indicator_of_notMem h₁,Set.indicator_of_mem h₂,if_neg h,if_pos hm,zero_add]
    · have h₂ : a ∉ Ioo 0 (min w (1-2*w)) := fun h' => hm (lt_min_iff.1 h'.2)
      simp only [Set.indicator_of_notMem h₁,Set.indicator_of_notMem h₂,if_neg h,if_neg hm,add_zero]

private theorem retention_zero_outside {w a : ℝ} (hw : 0 ≤ w) (ha : a ∉ Ioo (0:ℝ) (1/3)) :
    retention w a = 0 := by
  have hmin : min w (1-2*w) ≤ 1/3 := by
    by_cases hw' : w ≤ 1/3
    · exact (min_le_left ..).trans hw'
    · exact (min_le_right ..).trans (by linarith only [hw'])
  have h₁ : a ∉ Ioo w (1/3:ℝ) := fun h => ha ⟨hw.trans_lt h.1,h.2⟩
  have h₂ : a ∉ Ioo 0 (min w (1-2*w)) := fun h => ha ⟨h.1,h.2.trans_le hmin⟩
  simp only [retention,Set.indicator_of_notMem h₁,Set.indicator_of_notMem h₂,add_zero]

variable [Fintype V]

private theorem half_cut {x y : V} (hxy : x ≠ y) :
    (∑ cut : V → Bool, if cut x ≠ cut y then (1:ℝ) else 0) =
      (Fintype.card (V → Bool):ℝ)/2 := by
  let flip (cut : V → Bool) (v : V) : Bool := if v=x then !cut v else cut v
  have hinv : Function.Involutive flip := by
    intro cut
    funext v
    by_cases h : v=x <;> simp [flip,h]
  let e : (V→Bool) ≃ (V→Bool) := ⟨flip,flip,hinv,hinv⟩
  let f (cut : V → Bool) : ℝ := if cut x ≠ cut y then 1 else 0
  have hp (cut : V → Bool) : f (e cut) = 1-f cut := by
    change f (flip cut) = _
    unfold f
    simp only [flip,if_pos rfl,if_neg hxy.symm]
    cases hx : cut x <;> cases hy : cut y <;> norm_num
  have hs := e.sum_comp f
  simp only [hp,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hs
  change (∑ cut : V → Bool, f cut) = _ 
  linarith only [hs]

def directedCount (G : FiniteCover V) (a : ℝ) (cut : V → Bool) : ℝ :=
  ∑ x, ∑ y, if selected G a cut x y then 1 else 0

private def sumRetention (G : FiniteCover V) (a : ℝ) : ℝ :=
  ∑ x, ∑ y, if x≠y then retention (G.weight x y) a else 0

private theorem cut_mean (G : FiniteCover V) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) (1/3)) :
    (∑ cut : V → Bool, directedCount G a cut) =
      (Fintype.card (V → Bool):ℝ)*sumRetention G a := by
  have hp (x y : V) :
      (∑ cut : V → Bool, if selected G a cut x y then (1:ℝ) else 0) =
      (Fintype.card (V → Bool):ℝ) * (if x≠y then retention (G.weight x y) a else 0) := by
    by_cases hxy : x=y
    · subst y
      simp [selected_loopless]
    · rw [retention_middle ha, if_pos hxy]
      by_cases hlo : G.weight x y < a
      · have H (cut : V → Bool) : selected G a cut x y = true := by
          simp [selected,hxy,hlo]
        simp only [H,if_true,if_pos hlo,sum_const,card_univ,nsmul_eq_mul,mul_one]
      · rw [if_neg hlo]
        by_cases hm : a<G.weight x y ∧ a<1-2*G.weight x y
        · have H (cut : V → Bool) : (if selected G a cut x y then (1:ℝ) else 0) =
              if cut x ≠ cut y then 1 else 0 := by simp [selected,hxy,hlo,hm.1,hm.2]
          simp only [H,if_pos hm,half_cut hxy,div_eq_mul_inv,one_mul]
        · have H (cut : V → Bool) : selected G a cut x y = false := by
            have hn : ¬(a<G.weight x y ∧ a<1-2*G.weight x y ∧ cut x≠cut y) :=
              fun h => hm ⟨h.1,h.2.1⟩
            simp [selected,hlo,hn]
          simp only [H,Bool.false_eq_true,if_false,if_neg hm,sum_const_zero,mul_zero]
  unfold directedCount sumRetention
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  exact sum_congr rfl fun y _ => hp x y

private theorem sumRetention_integrable (G : FiniteCover V) : Integrable (sumRetention G) volume := by
  unfold sumRetention
  apply integrable_finsetSum
  intro x _
  apply integrable_finsetSum
  intro y _
  by_cases h : x≠y
  · simpa only [if_pos h] using retention_integrable (G.weight x y)
  · simp only [if_neg h]
    exact integrable_zero ℝ ℝ volume

/-- The expected survival of every edge can be achieved up to arbitrary
positive slack after choosing one threshold and one vertex cut. -/
theorem exists_dense_selection (G : FiniteCover V) {ε : ℝ} (heps : 0 < ε) :
    ∃ a ∈ Ioo (0:ℝ) (1/3), ∃ cut : V → Bool,
      (∑ x, ∑ y, if x≠y then 1-deletionBound (G.weight x y) else 0)-ε ≤ directedCount G a cut := by
  classical
  let lower : ℝ := ∑ x, ∑ y, if x≠y then 1-deletionBound (G.weight x y) else 0
  by_contra! h
  have hc : (0:ℝ) < Fintype.card (V → Bool) := by exact_mod_cast
    (Fintype.card_pos_iff.mpr (show Nonempty (V→Bool) from ⟨fun _ => false⟩))
  have hpoint (a : ℝ) :
      sumRetention G a ≤ (Ioo (0:ℝ) (1/3)).indicator (fun _ => lower-ε) a := by
    by_cases ha : a ∈ Ioo (0:ℝ) (1/3)
    · have hs := sum_le_sum (s := (univ : Finset (V→Bool))) (fun cut _ => (h a ha cut).le)
      rw [cut_mean G ha] at hs
      simp only [sum_const,card_univ,nsmul_eq_mul] at hs
      rw [Set.indicator_of_mem ha]
      exact le_of_mul_le_mul_left hs hc
    · rw [Set.indicator_of_notMem ha]
      unfold sumRetention
      have H (x y : V) : retention (G.weight x y) a = 0 := retention_zero_outside (G.weight_nonneg x y) ha
      simp only [H,ite_self,sum_const_zero,le_refl]
  have Hi := integral_mono (sumRetention_integrable G) (indicator_integrable 0 (1/3) (lower-ε)) hpoint
  rw [integral_indicator_interval] at Hi
  have hIntegral : (∫ a, sumRetention G a) =
      ∑ x,∑ y, if x≠y then ∫ a, retention (G.weight x y) a else 0 := by
    unfold sumRetention
    have hi (x y : V) : Integrable (fun a => if x≠y then retention (G.weight x y) a else 0) volume := by
      by_cases hz : x≠y
      · simpa only [if_pos hz] using retention_integrable (G.weight x y)
      · simp only [if_neg hz]
        exact integrable_zero ℝ ℝ volume
    rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
    apply sum_congr rfl
    intro x _
    rw [integral_finsetSum _ (fun y _ => hi x y)]
    apply sum_congr rfl
    intro y _
    by_cases hxy : x≠y <;> simp [hxy]
  have hlo : lower ≤ 3*(∫ a, sumRetention G a) := by
    rw [hIntegral,mul_sum]
    apply sum_le_sum
    intro x _
    rw [mul_sum]
    apply sum_le_sum
    intro y _
    by_cases hx : x≠y
    · simp only [if_pos hx]
      exact deletion_probability_bound ⟨G.weight_nonneg _ _, G.weight_le_one _ _⟩
    · simp [hx]
  norm_num at Hi
  linarith only [hlo,Hi,heps]


def offWeightAverage (G : FiniteCover V) : ℝ :=
  (∑ x,∑ y, if x≠y then G.weight x y else 0)/(Fintype.card V:ℝ)^2

def offDefectAverage (G : FiniteCover V) : ℝ :=
  (∑ x,∑ y, if x≠y then G.weight x y*(1-G.weight x y) else 0)/(Fintype.card V:ℝ)^2

theorem exists_dense_selection_normalized [Nonempty V] (G : FiniteCover V) {ε : ℝ} (heps : 0 < ε) :
    ∃ a ∈ Ioo (0:ℝ) (1/3), ∃ cut : V → Bool,
      1-(Fintype.card V:ℝ)⁻¹-offWeightAverage G-2*offDefectAverage G-ε ≤
        directedCount G a cut/(Fintype.card V:ℝ)^2 := by
  classical
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  obtain ⟨a,ha,cut,h⟩ := exists_dense_selection G (mul_pos heps (sq_pos_of_pos hn))
  refine ⟨a,ha,cut,?_⟩
  have hp (x y : V) : (if x≠y then 1-deletionBound (G.weight x y) else 0) =
      (if x≠y then (1:ℝ) else 0) - (if x≠y then G.weight x y else 0) -
        2*(if x≠y then G.weight x y*(1-G.weight x y) else 0) := by
    by_cases hh : x≠y <;> simp [hh,deletionBound] <;> ring
  have hrow (x : V) : (∑ y, if x≠y then (1:ℝ) else 0) = n-1 := by
    have hk (y : V) : (if x≠y then (1:ℝ) else 0) = 1 - if x=y then 1 else 0 := by
      by_cases h : x=y <;> simp [h]
    simp only [hk,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,Finset.sum_ite_eq,
      Finset.mem_univ,if_true,n]
  simp only [hp,sum_sub_distrib,← mul_sum,hrow,sum_const,card_univ,nsmul_eq_mul] at h
  change n*n-n*1 - _ - _ - ε*n^2 ≤ directedCount G a cut at h
  change 1-n⁻¹-offWeightAverage G-2*offDefectAverage G-ε ≤ directedCount G a cut/n^2
  apply (le_div_iff₀ (sq_pos_of_pos hn)).mpr
  unfold offWeightAverage offDefectAverage
  change (1-n⁻¹-(∑ x,∑ y, if x≠y then G.weight x y else 0)/n^2-
    2*((∑ x,∑ y, if x≠y then G.weight x y*(1-G.weight x y) else 0)/n^2)-ε)*n^2 ≤ _
  convert h using 1
  field_simp [hn.ne']

end

end Jacobson.EffectiveSupport.Screening


import Jacobson.CappedReduction
import Jacobson.GoodmanLower

/-! A single ordinary sequence of actual stationary, capped finite models
approaches the balanced global minimum, with convergent prices. -/
namespace Jacobson.CappedLimit
open Set Filter FiniteModel CappedReduction StationaryReduction MomentLimit
open scoped Topology

def admissible : Set (Variation.Fee × ℝ) := {z | ∃ (S : Example), S.model.bothFees = z.1 ∧
  z.2 ∈ Ioo (0:ℝ) 1 ∧ RowStationary S.model z.2 ∧ EdgeCapped S.model z.2}

private theorem produce {A : Type} [Fintype A] (M : FiniteModel A) {k : ℝ}
    (hr : M.fee .red < k) (hb : M.fee .blue < k) :
    ∃ z ∈ admissible, max z.1.1 z.1.2 < k := by
  classical
  obtain ⟨N,q,hq,h₁,h₂,hs,hc⟩ := stationary_capped_witness M hr hb
  exact ⟨(N.bothFees,q),⟨⟨_,inferInstance,N⟩,rfl,hq,hs,hc⟩,max_lt h₁ h₂⟩

private theorem admissible_compact : IsCompact (closure admissible) := by
  let K := (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ×ˢ Icc (0:ℝ) 1
  have hc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  apply hc.of_isClosed_subset isClosed_closure (closure_minimal _ hc.isClosed)
  rintro ⟨v,q⟩ ⟨S,h,hq,_,_⟩
  exact ⟨closure_attainable_box (subset_closure ⟨_,S.finite,S.model,h⟩),hq.1.le,hq.2.le⟩

private theorem augment_closure {v : Variation.Fee} (hv : v ∈ closure attainable)
    (c : Color) (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    (if c = .red then Variation.moreRed s v else Variation.moreBlue s v) ∈ closure attainable := by
  have maps : MapsTo (fun w => if c = .red then Variation.moreRed s w else Variation.moreBlue s w)
      attainable attainable := by
    rintro w ⟨A,i,M,rfl⟩
    refine ⟨A ⊕ Unit,inferInstance,M.augment c s hs.le hs'.le,?_⟩
    cases c
    · exact M.augment_red_fees ..
    · exact M.augment_blue_fees ..
  refine maps.closure ?_ hv
  cases c <;> simp [Variation.moreRed,Variation.moreBlue] <;> constructor <;> fun_prop

/-- Exact row equations and the two opposite-color caps hold at *every*
index. Both fees converge to the same global minimum, and the price is
chosen in each model before a joint convergent sequence is extracted. -/
theorem balanced_stationary_capped_sequence :
    ∃ t q : ℝ, 1/24 ≤ t ∧ t ≤ 1/10 ∧ q ∈ Icc (0:ℝ) 1 ∧
      (∀ v ∈ closure attainable, t ≤ max v.1 v.2) ∧
      (FractionalJacobsonLowerBound ↔ t=1/10) ∧
      ∃ S : ℕ → Example, ∃ price : ℕ → ℝ,
        (∀ n, price n ∈ Ioo (0:ℝ) 1 ∧ RowStationary (S n).model (price n) ∧
          EdgeCapped (S n).model (price n)) ∧
        Tendsto (fun n => ((S n).model.bothFees,price n)) atTop (𝓝 ((t,t),q)) := by
  let f (z : Variation.Fee × ℝ) := max z.1.1 z.1.2
  have cts : Continuous f := (continuous_fst.comp continuous_fst).max (continuous_snd.comp continuous_fst)
  obtain ⟨z,hz,_⟩ := produce ExtremalValue.pentagonModel (k := 1)
    (by rw [ExtremalValue.pentagon_fees]; norm_num) (by rw [ExtremalValue.pentagon_fees]; norm_num)
  obtain ⟨w,hw,hmin⟩ := admissible_compact.exists_isMinOn ⟨z,subset_closure hz⟩ cts.continuousOn
  let t := f w
  have allMin : ∀ v ∈ closure attainable, t ≤ max v.1 v.2 := by
    have hsub : attainable ⊆ {v : Variation.Fee | t ≤ max v.1 v.2} := by
      rintro v ⟨A,i,M,rfl⟩
      change t ≤ max (M.fee .red) (M.fee .blue)
      by_contra! h
      obtain ⟨u,hu,lt⟩ := produce M ((le_max_left ..).trans_lt h) ((le_max_right ..).trans_lt h)
      exact lt.not_ge (hmin (subset_closure hu))
    exact fun _ hv => closure_minimal hsub (isClosed_le continuous_const (continuous_fst.max continuous_snd)) hv
  have proj : MapsTo Prod.fst admissible attainable := by
    rintro z ⟨S,he,_,_,_⟩
    exact ⟨_,S.finite,S.model,he⟩
  have hw' : w.1 ∈ closure attainable := proj.closure continuous_fst hw
  have hbox := closure_attainable_box hw'
  have eq := Variation.fees_equal_at_minimum (S := closure attainable) (v := w.1)
    ⟨hbox.1.1,hbox.2.1⟩
    (fun s hs hs' => augment_closure hw' .blue s hs hs')
    (fun s hs hs' => augment_closure hw' .red s hs hs') allMin
  have he : w.1 = (t,t) := by
    change w.1 = (max w.1.1 w.1.2,max w.1.1 w.1.2)
    apply Prod.ext <;> simp [eq]
  have priceMem : MapsTo Prod.snd admissible (Icc (0:ℝ) 1) := by
    rintro z ⟨_,_,hp,_,_⟩
    exact ⟨hp.1.le,hp.2.le⟩
  have hq := priceMem.closure continuous_snd hw
  rw [isClosed_Icc.closure_eq] at hq
  have htmem : (t,t) ∈ closure attainable := he ▸ hw'
  have hlo : 1/24 ≤ t := by simpa using Goodman.closure_fee_lower _ htmem
  have hhi : t ≤ 1/10 := by simpa using allMin _ (subset_closure ExtremalValue.tenth_attainable)
  refine ⟨t,w.2,hlo,hhi,hq,allMin,⟨fun h => le_antisymm hhi ?_,?_⟩,?_⟩
  · simpa using ExtremalValue.fractional_iff_closure.mp h _ htmem
  · intro h
    exact ExtremalValue.fractional_iff_closure.mpr fun v hv => h ▸ allMin v hv
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp hw
  choose S hS hq' hr hc using hu
  refine ⟨S,fun n => (u n).2,fun n => ⟨hq' n,hr n,hc n⟩,?_⟩
  have hh : w = ((t,t),w.2) := Prod.ext he rfl
  simpa only [hS, Prod.mk.eta, ← hh] using hl

end Jacobson.CappedLimit

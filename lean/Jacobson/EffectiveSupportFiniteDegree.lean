import Jacobson.EffectiveSupportFiniteOrientation

namespace Jacobson

open Set Filter FlagSampling
open scoped BigOperators Topology

namespace FiniteModel

variable {V : Type} [Fintype V]

noncomputable def totalRowFee (M : FiniteModel V) (x : V) : ℝ :=
  M.rowFee .red x+M.rowFee .blue x

noncomputable def centeredTotalRowFee (M : FiniteModel V) (x : V) : ℝ :=
  M.totalRowFee x-(M.fee .red+M.fee .blue)

noncomputable def pricedFee (M : FiniteModel V) (θ : ℝ) : ℝ :=
  θ*M.fee .red+(1-θ)*M.fee .blue

private theorem expect_add' (μ : V → ℝ) (f g : V → ℝ) :
    expect μ (fun x => f x+g x) = expect μ f+expect μ g := by
  simp only [FlagSampling.expect,mul_add,Finset.sum_add_distrib]

private theorem expect_const (M : FiniteModel V) (r : ℝ) :
    expect M.vertexMass (fun _ => r) = r := by
  simp [FlagSampling.expect, ← Finset.sum_mul, M.vertexMass_total]

theorem totalRowFee_eq_expect_weight (M : FiniteModel V) (x : V) :
    M.totalRowFee x = expect M.vertexMass (M.weight x) := by
  have h (y : V) : M.colorWeight .red x y+M.colorWeight .blue x y = M.weight x y := by
    cases hc : M.color x y <;> simp [colorWeight,hc]
  unfold totalRowFee rowFee
  rw [← expect_add']
  simp only [h]

theorem totalRowFee_bounds (M : FiniteModel V) (x : V) : M.totalRowFee x ∈ Icc (0:ℝ) 1 := by
  rw [M.totalRowFee_eq_expect_weight]
  exact ⟨expect_nonneg M.vertexMass_nonneg (M.weight_nonneg x),
    (expect_mono M.vertexMass_nonneg (M.weight_le_one x)).trans_eq (M.expect_const 1)⟩

theorem expect_totalRowFee (M : FiniteModel V) :
    expect M.vertexMass M.totalRowFee = M.fee .red+M.fee .blue := by
  unfold totalRowFee
  exact expect_add' M.vertexMass _ _

theorem expect_centeredTotalRowFee (M : FiniteModel V) :
    expect M.vertexMass M.centeredTotalRowFee = 0 := by
  have he := expect_linear M.vertexMass M.totalRowFee
    (fun _ => M.fee .red+M.fee .blue) 1 (-1)
  rw [M.expect_totalRowFee,M.expect_const] at he
  change expect M.vertexMass (fun x => M.totalRowFee x-(M.fee .red+M.fee .blue)) = 0
  simpa only [one_mul,neg_one_mul,← sub_eq_add_neg,sub_self] using he

/-- The expected total weight to any fixed root system is the sum of
the root row fees, under the original vertex probabilities. -/
theorem expect_root_weight_sum (M : FiniteModel V) {I : Type*} [Fintype I] (a : I → V) :
    expect M.vertexMass (fun x => ∑ i, M.weight x (a i)) = ∑ i, M.totalRowFee (a i) := by
  simp only [M.totalRowFee_eq_expect_weight, FlagSampling.expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by
    rw [M.weight_symm x (a i)]

private theorem rowFee_nonneg' (M : FiniteModel V) (c : Color) (x : V) :
    0 ≤ M.rowFee c x :=
  expect_nonneg M.vertexMass_nonneg (M.colorWeight_nonneg c x)

theorem priced_row_error (M : FiniteModel V) {q : ℝ}
    (h : StationaryReduction.RowStationary M q) {x : V} (hx : 0 < M.vertexMass x)
    (θ t : ℝ) :
    |θ*M.rowFee .red x+(1-θ)*M.rowFee .blue x-t| ≤ |θ-q|+|M.pricedFee q-t| := by
  let A := M.rowFee .red x
  let B := M.rowFee .blue x
  have hA : 0 ≤ A := M.rowFee_nonneg' .red x
  have hB : 0 ≤ B := M.rowFee_nonneg' .blue x
  have hD : A+B ≤ 1 := (M.totalRowFee_bounds x).2
  have habs : |A-B| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hA,hB,hD]
  have hs : q*A+(1-q)*B = M.pricedFee q := h x hx
  have he : θ*A+(1-θ)*B-t = (θ-q)*(A-B)+(M.pricedFee q-t) := by linarith only [hs]
  change |θ*A+(1-θ)*B-t| ≤ _
  rw [he]
  apply (abs_add_le _ _).trans
  have hm : |(θ-q)*(A-B)| ≤ |θ-q| := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left habs (abs_nonneg (θ-q))
  exact add_le_add hm le_rfl

theorem degree_defect_near_half (M : FiniteModel V) {q : ℝ}
    (hq₀ : 2491/5000 ≤ q) (hq₁ : q ≤ 1/2) (ht : M.pricedFee q ≤ 1/10)
    (h : StationaryReduction.RowStationary M q) {x : V} (hx : 0 < M.vertexMass x) :
    |M.totalRowFee x-2*M.pricedFee q| ≤ 724/1000000 := by
  let A := M.rowFee .red x
  let B := M.rowFee .blue x
  have hA : 0 ≤ A := M.rowFee_nonneg' .red x
  have hB : 0 ≤ B := M.rowFee_nonneg' .blue x
  have hD : 0 ≤ A+B := add_nonneg hA hB
  have hs : q*A+(1-q)*B = M.pricedFee q := h x hx
  have hq : q*(A+B) ≤ M.pricedFee q := by
    nlinarith only [hs,mul_nonneg (show 0 ≤ 1-2*q by linarith) hB]
  have hu : A+B ≤ (1/10)/(2491/5000) :=
    (le_div_iff₀ (by norm_num : (0:ℝ) < 2491/5000)).2
      (by simpa only [mul_comm] using (mul_le_mul_of_nonneg_right hq₀ hD).trans (hq.trans ht))
  have habs : |A-B| ≤ A+B := by rw [abs_le]; constructor <;> linarith only [hA,hB]
  have he : A+B-2*M.pricedFee q = (1-2*q)*(A-B) := by linarith only [hs]
  change |A+B-2*M.pricedFee q| ≤ _
  rw [he,abs_mul,abs_of_nonneg (show 0 ≤ 1-2*q by linarith)]
  calc
    _ ≤ (1-2*(2491/5000))*((1/10)/(2491/5000)) :=
      mul_le_mul (by linarith) (habs.trans hu) (abs_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num

#print axioms expect_root_weight_sum
#print axioms expect_centeredTotalRowFee
#print axioms degree_defect_near_half

end FiniteModel

namespace CappedLimit

open MomentLimit FiniteModel StationaryReduction

theorem pricedFee_tendsto {S : ℕ → Example} {price : ℕ → ℝ} {t θ : ℝ}
    (h : Tendsto (fun n => ((S n).model.bothFees,price n)) atTop (𝓝 ((t,t),θ))) :
    Tendsto (fun n => (S n).model.pricedFee (price n)) atTop (𝓝 t) := by
  have hp : Tendsto price atTop (𝓝 θ) := h.snd_nhds
  have hr : Tendsto (fun n => (S n).model.fee .red) atTop (𝓝 t) := h.fst_nhds.fst_nhds
  have hb : Tendsto (fun n => (S n).model.fee .blue) atTop (𝓝 t) := h.fst_nhds.snd_nhds
  have he : θ*t+(1-θ)*t=t := by ring
  have h₁ : Tendsto (fun n => 1-price n) atTop (𝓝 (1-θ)) := tendsto_const_nhds.sub hp
  simpa only [pricedFee,he] using (hp.mul hr).add (h₁.mul hb)

theorem limiting_price_uniform_row_error {S : ℕ → Example} {price : ℕ → ℝ} {t θ : ℝ}
    (h : Tendsto (fun n => ((S n).model.bothFees,price n)) atTop (𝓝 ((t,t),θ)))
    (hstat : ∀ n, RowStationary (S n).model (price n)) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ n x, 0 < (S n).model.vertexMass x →
        |θ*(S n).model.rowFee .red x+(1-θ)*(S n).model.rowFee .blue x-t| ≤ err n := by
  refine ⟨fun n => |θ-price n|+|(S n).model.pricedFee (price n)-t|,?_,fun n _ hx =>
    (S n).model.priced_row_error (hstat n) hx θ t⟩
  have hp : Tendsto price atTop (𝓝 θ) := h.snd_nhds
  have hPrice : Tendsto (fun n => θ-price n) atTop (𝓝 (θ-θ)) := tendsto_const_nhds.sub hp
  have hFee : Tendsto (fun n => (S n).model.pricedFee (price n)-t) atTop (𝓝 (t-t)) :=
    (pricedFee_tendsto h).sub tendsto_const_nhds
  have hlim := hPrice.abs.add hFee.abs
  simpa only [sub_self,abs_zero,add_zero] using hlim

/-- The oriented sequence of exact finite row equations already supplies
the centered and absolute degree bounds required by the near-half
root replacement branch. The centered degree has exact mean zero
even before the two finite fees become equal in the limit. -/
theorem eventually_root_degree_bounds {S : ℕ → Example} {price : ℕ → ℝ} {t θ : ℝ}
    (h : Tendsto (fun n => ((S n).model.bothFees,price n)) atTop (𝓝 ((t,t),θ)))
    (hprice : ∀ n, price n ≤ 1/2) (hstat : ∀ n, RowStationary (S n).model (price n))
    (hθ : 2491/5000 < θ) (ht : t < 1/10) :
    ∀ᶠ n in atTop,
      ((S n).model.fee .red < 1/10 ∧ (S n).model.fee .blue < 1/10) ∧
      ∀ x, 0 < (S n).model.vertexMass x →
        |(S n).model.centeredTotalRowFee x| ≤ 728/1000000 ∧
        |(S n).model.totalRowFee x-2*t| ≤ 728/1000000 ∧
        2*t-728/1000000 ≤ (S n).model.totalRowFee x ∧
        (S n).model.totalRowFee x ≤ 1/5+728/1000000 := by
  have hp : Tendsto price atTop (𝓝 θ) := h.snd_nhds
  have hr : Tendsto (fun n => (S n).model.fee .red) atTop (𝓝 t) := h.fst_nhds.fst_nhds
  have hb : Tendsto (fun n => (S n).model.fee .blue) atTop (𝓝 t) := h.fst_nhds.snd_nhds
  have hf := pricedFee_tendsto h
  have h2t := hf.const_mul 2
  have hcent : Tendsto (fun n =>
      2*(S n).model.pricedFee (price n)-((S n).model.fee .red+(S n).model.fee .blue)) atTop (𝓝 0) := by
    have he : 2*t-(t+t)=0 := by ring
    simpa only [he] using h2t.sub (hr.add hb)
  have hcent' : ∀ᶠ n in atTop,
      |2*(S n).model.pricedFee (price n)-((S n).model.fee .red+(S n).model.fee .blue)| ≤ 4/1000000 := by
    simpa only [Real.dist_eq,sub_zero] using
      (Metric.tendsto_nhds.1 hcent (4/1000000) (by norm_num)).mono fun _ hh => hh.le
  have h2t' : ∀ᶠ n in atTop, |2*(S n).model.pricedFee (price n)-2*t| ≤ 4/1000000 := by
    simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.1 h2t (4/1000000) (by norm_num)).mono fun _ hh => hh.le
  filter_upwards [tendsto_const_nhds.eventually_lt hp hθ,
    hf.eventually_lt tendsto_const_nhds ht,hr.eventually_lt tendsto_const_nhds ht,
    hb.eventually_lt tendsto_const_nhds ht,hcent',h2t'] with n hq hfee hlo hhi hc₁ hc₂
  refine ⟨⟨hlo,hhi⟩,fun x hx => ?_⟩
  let M := (S n).model
  let A := M.totalRowFee x
  let B := 2*M.pricedFee (price n)
  have hAB : |A-B| ≤ 724/1000000 :=
    M.degree_defect_near_half hq.le (hprice n) hfee.le (hstat n) hx
  have hstep {C : ℝ} (hBC : |B-C| ≤ 4/1000000) : |A-C| ≤ 728/1000000 := by
    have hAC := (abs_sub_le A B C).trans (add_le_add hAB hBC)
    exact hAC.trans (by norm_num)
  have hkey := hstep hc₂
  exact ⟨hstep hc₁,hkey,by linarith only [(abs_le.mp hkey).1],
    by linarith only [(abs_le.mp hkey).2,ht]⟩

#print axioms limiting_price_uniform_row_error
#print axioms eventually_root_degree_bounds

end CappedLimit

end Jacobson

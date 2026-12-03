import Jacobson.EffectiveSupportFiniteModelLaws
import Jacobson.EffectiveSupportWeakSubsequence
import Jacobson.CappedLimit

namespace Jacobson.EffectiveSupport.Sampling

open Filter MeasureTheory Set
open Jacobson.MomentLimit Jacobson.WeightLimits
open Jacobson.FiniteModel FiniteCoverStatistics
open scoped Topology NNReal

/-- Both limiting laws come from the same finite models and the same
ultrafilter. The selected ordinary finite covers have the same limits
and preserve the capped constraints at the selected model prices. -/
structure CappedSequenceLaws (U : Ultrafilter ℕ) (S : ℕ → Example) (price : ℕ → ℝ) where
  pos : ℕ → ℕ
  increasing : StrictMono pos
  G : ∀ n : ℕ, FiniteCover (Fin ((n+1)^3))
  ν : Bool → FiniteMeasure Weight
  cap : ∀ n u v, u ≠ v → (G n).color u v = true →
    (G n).weight u v ≤ price (pos n)/(1-price (pos n))
  weak_samples : ∀ c, Tendsto (fun n => empiricalLaw (G n) c) atTop (𝓝 (ν c))
  weak_models : ∀ c, Tendsto (fun n => (S n).model.compactColorLaw c) (↑U : Filter ℕ) (𝓝 (ν c))

theorem exists_cappedSequenceLaws (U : Ultrafilter ℕ) (hU : (↑U : Filter ℕ) ≤ atTop)
    (S : ℕ → Example) (price : ℕ → ℝ)
    (hprice : ∀ n, price n < 1)
    (hcap : ∀ n, CappedReduction.EdgeCapped (S n).model (price n)) :
    Nonempty (CappedSequenceLaws U S price) := by
  let ν (n : ℕ) (c : Bool) := (S n).model.compactColorLaw c
  have hmass (n : ℕ) (c : Bool) : (ν n c).mass ≤ 1 := by
    exact_mod_cast (S n).model.compactColorLaw_mass_le_one c
  obtain ⟨φ,hφ,L,hL⟩ := exists_joint_weak_subsequence_along U hU ν hmass
  have hsize (n : ℕ) : 0 < (n+1)^3 := by positivity
  let (n : ℕ) : Nonempty (Fin ((n+1)^3)) := ⟨⟨0,hsize n⟩⟩
  choose G hC hObs using fun n : ℕ => (S (φ n)).model.exists_capped_moment_sample
    (hprice (φ n)) (hcap (φ n)) (hsize n) n
  refine ⟨⟨φ,hφ,G,L,hC,fun c => ?_,fun c => (hL c).2.2⟩⟩
  apply weak_convergence_of_sample_moments (fun n => empiricalLaw_mass_le_one (G n) c)
    (by exact_mod_cast (hL c).1) (hL c).2.1
  exact fun n k => hObs n c k

namespace CappedSequenceLaws

variable {U : Ultrafilter ℕ} {S : ℕ → Example} {price : ℕ → ℝ}
variable (D : CappedSequenceLaws U S price)

theorem variance_tendsto :
    Tendsto (fun n => (S n).model.weightVariance) (↑U : Filter ℕ) (𝓝 (lawVariance D.ν)) := by
  simpa only [FiniteModel.compactColorLaw_variance] using lawVariance_tendsto D.weak_models

theorem variance_le_of_upper {V : ℝ}
    (h : ∀ ε > 0, ∀ᶠ n in (↑U : Filter ℕ), (S n).model.weightVariance ≤ V+ε) :
    lawVariance D.ν ≤ V :=
  le_of_forall_pos_le_add fun ε hε => le_of_tendsto D.variance_tendsto (h ε hε)

theorem balanced_first_moments {t θ : ℝ} (hU : (↑U : Filter ℕ) ≤ atTop)
    (h : Tendsto (fun n => ((S n).model.bothFees,price n)) atTop (𝓝 ((t,t),θ))) (c : Bool) :
    (∫ w : Weight, (w:ℝ) ∂(D.ν c : Measure Weight)) = t := by
  let f : C(Weight,ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
  have hf := (FiniteMeasure.continuous_integral_continuousMap f).continuousAt.tendsto.comp (D.weak_models c)
  change Tendsto (fun n => ∫ w : Weight, (w:ℝ) ∂((S n).model.compactColorLaw c : Measure Weight))
    (↑U : Filter ℕ) (𝓝 (∫ w : Weight, (w:ℝ) ∂(D.ν c : Measure Weight))) at hf
  simp only [FiniteModel.compactColorLaw_firstMoment] at hf
  apply tendsto_nhds_unique hf
  cases c
  · exact h.fst_nhds.fst_nhds.mono_left hU
  · exact h.fst_nhds.snd_nhds.mono_left hU

theorem supports_at {q θ : ℝ} {t : ℝ≥0}
    (hU : (↑U : Filter ℕ) ≤ atTop)
    (h : Tendsto (fun n => ((S n).model.bothFees,price n)) atTop (𝓝 (((t:ℝ),(t:ℝ)),θ)))
    (hq₀ : 1/2 ≤ q) (hq₁ : q < 1) (hθ : θ < 1) (hθq : θ/(1-θ) ≤ q)
    (ht : 0 < (t:ℝ)) (hmin : ∀ v ∈ FiniteModel.attainable, (t:ℝ) ≤ max v.1 v.2) :
    Nonempty (FiniteFloorSupports q t D.ν) := by
  have hp := h.snd_nhds.comp D.increasing.tendsto_atTop
  have hratio : Tendsto (fun n => price (D.pos n)/(1-price (D.pos n))) atTop
      (𝓝 (θ/(1-θ))) := hp.div (tendsto_const_nhds.sub hp) (by linarith)
  have hcap : ∀ d > 0, ∀ᶠ n in atTop, ∀ u v, u ≠ v → (D.G n).color u v = true →
      (D.G n).weight u v ≤ q+d := by
    intro d hd
    have hs : θ/(1-θ) < q+d := by linarith
    filter_upwards [hratio.eventually_lt tendsto_const_nhds hs] with n hn u v huv hc
    exact (D.cap n u v huv hc).trans hn.le
  have hsize : Tendsto (fun n : ℕ => (n+1)^3) atTop atTop :=
    tendsto_atTop_atTop.mpr fun k => ⟨k,fun n hn => hn.trans ((Nat.le_succ n).trans
      (Nat.le_self_pow (by decide : 3 ≠ 0) (n+1)))⟩
  exact exists_finiteFloorSupports (fun n => by positivity) hsize D.G hq₀ hq₁
    hcap D.ν D.weak_samples t ht (D.balanced_first_moments hU h) hmin

theorem theta_gt4966 {θ : ℝ} {t : ℝ≥0}
    (hU : (↑U : Filter ℕ) ≤ atTop)
    (h : Tendsto (fun n => ((S n).model.bothFees,price n)) atTop (𝓝 (((t:ℝ),(t:ℝ)),θ)))
    (ht₀ : baseCost ≤ (t:ℝ)) (ht₁ : (t:ℝ) ≤ 1/10)
    (hmin : ∀ v ∈ FiniteModel.attainable, (t:ℝ) ≤ max v.1 v.2)
    (hV : lawVariance D.ν ≤ 3297/1000000+1/5-2*baseCost) :
    2483/5000 < θ := by
  by_contra! hθ
  have hθ₁ : θ < 1 := hθ.trans_lt (by norm_num)
  have hcap : θ/(1-θ) ≤ (2483/2517 : ℝ) :=
    (monotone_blue_cap hθ (by norm_num)).trans_eq (by norm_num)
  have ht : 0 < (t:ℝ) := (show 0 < baseCost by norm_num [baseCost]).trans_le ht₀
  obtain ⟨E⟩ := D.supports_at hU h (by norm_num) (by norm_num) hθ₁ hcap ht hmin
  exact E.excludeAt4966 ht₀ ht₁ hV

theorem theta_gt4982 {θ : ℝ} {t : ℝ≥0}
    (hU : (↑U : Filter ℕ) ≤ atTop)
    (h : Tendsto (fun n => ((S n).model.bothFees,price n)) atTop (𝓝 (((t:ℝ),(t:ℝ)),θ)))
    (ht₀ : baseCost ≤ (t:ℝ)) (ht₁ : (t:ℝ) ≤ 1/10)
    (hmin : ∀ v ∈ FiniteModel.attainable, (t:ℝ) ≤ max v.1 v.2)
    (hV : lawVariance D.ν ≤ 219/125000+1/5-2*baseCost) :
    2491/5000 < θ := by
  by_contra! hθ
  have hθ₁ : θ < 1 := hθ.trans_lt (by norm_num)
  have hcap : θ/(1-θ) ≤ (2491/2509 : ℝ) :=
    (monotone_blue_cap hθ (by norm_num)).trans_eq (by norm_num)
  have ht : 0 < (t:ℝ) := (show 0 < baseCost by norm_num [baseCost]).trans_le ht₀
  obtain ⟨E⟩ := D.supports_at hU h (by norm_num) (by norm_num) hθ₁ hcap ht hmin
  exact E.excludeAt4982 ht₀ ht₁ hV

end CappedSequenceLaws

#print axioms exists_cappedSequenceLaws
#print axioms CappedSequenceLaws.supports_at
#print axioms CappedSequenceLaws.theta_gt4966
#print axioms CappedSequenceLaws.theta_gt4982

end Jacobson.EffectiveSupport.Sampling

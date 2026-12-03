import Jacobson.EffectiveSupportEmpirical
import Mathlib.Topology.ContinuousMap.Weierstrass

namespace Jacobson.EffectiveSupport.Sampling

open MeasureTheory Filter Polynomial
open Jacobson.WeightLimits FiniteCoverStatistics
open scoped Topology Polynomial

private theorem polynomial_integrable (ν : FiniteMeasure Weight) (p : ℝ[X]) :
    Integrable (fun w : Weight => p.eval (w:ℝ)) (ν : Measure Weight) :=
  (p.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem polynomial_convergence {μn : ℕ → FiniteMeasure Weight} {μ : FiniteMeasure Weight}
    (hpowers : ∀ k : ℕ, Tendsto (fun n => ∫ w : Weight, (w:ℝ)^k ∂(μn n : Measure Weight)) atTop
      (𝓝 (∫ w : Weight, (w:ℝ)^k ∂(μ : Measure Weight)))) (p : ℝ[X]) :
    Tendsto (fun n => ∫ w : Weight, p.eval (w:ℝ) ∂(μn n : Measure Weight)) atTop
      (𝓝 (∫ w : Weight, p.eval (w:ℝ) ∂(μ : Measure Weight))) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    have hadd (ν : FiniteMeasure Weight) : (∫ w : Weight, (p+r).eval (w:ℝ) ∂(ν : Measure Weight)) =
        (∫ w : Weight, p.eval (w:ℝ) ∂(ν : Measure Weight)) +
        (∫ w : Weight, r.eval (w:ℝ) ∂(ν : Measure Weight)) := by
      rw [show (fun w : Weight => (p+r).eval (w:ℝ)) =
        (fun w : Weight => p.eval (w:ℝ) + r.eval (w:ℝ)) from funext fun w => Polynomial.eval_add]
      exact integral_add (polynomial_integrable ν p) (polynomial_integrable ν r)
    simpa only [hadd] using hp.add hr
  | monomial k a =>
    simpa only [Polynomial.eval_monomial, integral_const_mul] using (hpowers k).const_mul a

/-- On the compact weight interval, convergence of every power moment
of uniformly bounded-mass laws implies weak convergence. -/
theorem weak_convergence_of_power_moments {μn : ℕ → FiniteMeasure Weight} {μ : FiniteMeasure Weight}
    (hnmass : ∀ n, ((μn n).mass : ℝ) ≤ 1) (hmass : (μ.mass : ℝ) ≤ 1)
    (hpowers : ∀ k : ℕ, Tendsto (fun n => ∫ w : Weight, (w:ℝ)^k ∂(μn n : Measure Weight)) atTop
      (𝓝 (∫ w : Weight, (w:ℝ)^k ∂(μ : Measure Weight)))) :
    Tendsto μn atTop (𝓝 μ) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.2
  intro f
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hε₄ : 0 < ε/4 := by positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 f.toContinuousMap (ε/4) hε₄
  have hpoint (w : Weight) : ‖p.eval (w:ℝ)-f w‖ ≤ ε/4 :=
    ((ContinuousMap.norm_lt_iff _ hε₄).mp hp w).le
  have hdiff (ν : FiniteMeasure Weight) (hν : (ν.mass : ℝ) ≤ 1) :
      |(∫ w : Weight, p.eval (w:ℝ) ∂(ν : Measure Weight)) -
        (∫ w : Weight, f w ∂(ν : Measure Weight))| ≤ ε/4 := by
    rw [← integral_sub (polynomial_integrable ν p) (f.integrable ν)]
    have h := norm_integral_le_of_norm_le_const (μ := (ν : Measure Weight)) (C := ε/4)
      (Filter.Eventually.of_forall hpoint)
    simp only [Real.norm_eq_abs] at h
    have hm : (ν : Measure Weight).real Set.univ = (ν.mass : ℝ) := by
      unfold Measure.real
      rw [← FiniteMeasure.ennreal_mass (μ := ν)]
      exact ENNReal.coe_toReal _
    rw [hm] at h
    exact h.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hν hε₄.le)
  have hpconv := Metric.tendsto_nhds.1 (polynomial_convergence hpowers p) (ε/4) hε₄
  filter_upwards [hpconv] with n hn
  rw [Real.dist_eq] at hn ⊢
  have hn₀ := hdiff (μn n) (hnmass n)
  have hn₁ := hdiff μ hmass
  let A := ∫ w : Weight, f w ∂(μn n : Measure Weight)
  let B := ∫ w : Weight, p.eval (w:ℝ) ∂(μn n : Measure Weight)
  let C := ∫ w : Weight, p.eval (w:ℝ) ∂(μ : Measure Weight)
  let D := ∫ w : Weight, f w ∂(μ : Measure Weight)
  change |A-D| < ε
  have hAB : |A-B| ≤ ε/4 := by rw [abs_sub_comm]; exact hn₀
  have hBC : |B-C| < ε/4 := hn
  have hCD : |C-D| ≤ ε/4 := hn₁
  have hA := abs_sub_le A B D
  have hB := abs_sub_le B C D
  linarith only [hAB,hBC,hCD,hA,hB,hε]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ}
variable {color : Ω × Ω × Ω → Bool} {weight : Ω × Ω × Ω → ℝ}

/-- The accuracy of testing the first `n+1` powers on the cubic sample
order tends to zero. This estimate is uniform in the seed model. -/
theorem moment_sample_error_tendsto :
    Tendsto (fun n : ℕ => √(16*(n+1)/(((n+1)^3:ℕ):ℝ))+loopDensity (Fin ((n+1)^3)))
      atTop (𝓝 0) := by
  have hg : Tendsto (fun n : ℕ => (n+1 : ℕ)) atTop atTop :=
    (show StrictMono (fun n : ℕ => n+1) from fun _ _ h => Nat.add_lt_add_right h 1).tendsto_atTop
  have hCast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hR : Tendsto (fun n : ℕ => ((n+1 : ℕ):ℝ)⁻¹) atTop (𝓝 0) := hInv.comp (hCast.comp hg)
  have hRate : Tendsto (fun n : ℕ => 5*((n+1 : ℕ):ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hR.const_mul 5
  apply squeeze_zero (fun _ => by unfold loopDensity; positivity) _ hRate
  intro n
  simp only [loopDensity, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  let a : ℝ := (n:ℝ)+1
  have ha : 0 < a := by unfold a; positivity
  have ha₁ : 1 ≤ a := by unfold a; linarith only [Nat.cast_nonneg (α := ℝ) n]
  have heq : (16*a)/a^3 = (4/a)^2 := by field_simp; norm_num
  have hsub : 1/a^3 ≤ a⁻¹ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_left zero_le_one ha (le_self_pow₀ ha₁ (by decide))
  change √(16*a/a^3) + 1/a^3 ≤ _
  rw [heq, Real.sqrt_sq (by positivity : 0 ≤ 4/a), div_eq_mul_inv]
  change _ ≤ 5*a⁻¹
  linarith only [hsub]

/-- Moment samples may approximate varying measures, provided the
measures themselves converge on the same sequence. -/
theorem weak_convergence_of_sample_moments {X Y : ℕ → FiniteMeasure Weight}
    {ν : FiniteMeasure Weight} (hMassX : ∀ n, ((X n).mass : ℝ) ≤ 1)
    (hMass : (ν.mass : ℝ) ≤ 1) (hY : Tendsto Y atTop (𝓝 ν))
    (hObs : ∀ n (k : Fin (n+1)), abs (
      (∫ w : Weight, (w:ℝ)^(k:ℕ) ∂(X n : Measure Weight)) -
      (∫ w : Weight, (w:ℝ)^(k:ℕ) ∂(Y n : Measure Weight))) ≤
        √(16*(n+1)/(((n+1)^3:ℕ):ℝ))+loopDensity (Fin ((n+1)^3))) :
    Tendsto X atTop (𝓝 ν) := by
  apply weak_convergence_of_power_moments hMassX hMass
  intro k
  let f : C(Weight,ℝ) := ⟨fun w => (w:ℝ)^k,continuous_subtype_val.pow k⟩
  let integr (v : FiniteMeasure Weight) := ∫ w, f w ∂(v : Measure Weight)
  have hOther : Tendsto (fun n => integr (Y n)) atTop (𝓝 (integr ν)) :=
    (FiniteMeasure.continuous_integral_continuousMap f).continuousAt.tendsto.comp hY
  have hDiff : Tendsto (fun n => integr (X n)-integr (Y n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      moment_sample_error_tendsto
    refine eventually_atTop.2 ⟨k,fun n hnk => ?_⟩
    rw [Real.norm_eq_abs]
    exact hObs n ⟨k,Nat.lt_succ_of_le hnk⟩
  change Tendsto (fun n => integr (X n)) atTop (𝓝 (integr ν))
  simpa only [sub_add_cancel,zero_add] using hDiff.add hOther

/-- Finite valid capped samples approximating the compact real-weight
law of each color simultaneously in the weak topology. -/
theorem FeasibleDecoratedModel.exists_weakly_convergent_samples
    (M : FeasibleDecoratedModel μ q color weight) :
    ∃ G : ∀ n : ℕ, FiniteCover (Fin ((n+1)^3)),
      (∀ n u v, u ≠ v → (G n).color u v = true → (G n).weight u v ≤ q) ∧
      ∀ c, Tendsto (fun n => empiricalLaw (G n) c) atTop (𝓝 (M.compactColorWeightLaw c)) := by
  have hN (n : ℕ) : 0 < (n+1)^3 := by positivity
  let (n : ℕ) : Nonempty (Fin ((n+1)^3)) := ⟨⟨0,hN n⟩⟩
  choose G hcap hobs using
    fun n : ℕ => M.exists_moment_sample (V := Fin ((n+1)^3)) n
  refine ⟨G,hcap,fun c => ?_⟩
  apply weak_convergence_of_sample_moments
    (fun n => empiricalLaw_mass_le_one (G n) c) (M.compactColorWeightLaw_mass_le_one c)
    tendsto_const_nhds
  exact fun n k => by simpa only [Fintype.card_fin] using hobs n c k

#print axioms weak_convergence_of_power_moments
#print axioms weak_convergence_of_sample_moments
#print axioms FeasibleDecoratedModel.exists_weakly_convergent_samples

end Jacobson.EffectiveSupport.Sampling

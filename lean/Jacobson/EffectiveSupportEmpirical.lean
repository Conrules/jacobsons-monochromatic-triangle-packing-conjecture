import Jacobson.EffectiveSupportCompact
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

namespace Jacobson.EffectiveSupport.Sampling

open MeasureTheory Set
open Jacobson.WeightLimits
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace FiniteCoverStatistics

private def point (G : FiniteCover V) (p : V × V) : Weight :=
  ⟨G.weight p.1 p.2,⟨G.weight_nonneg _ _,G.weight_le_one _ _⟩⟩

private noncomputable def coefficient (G : FiniteCover V) (c : Bool) (p : V × V) : ℝ :=
  if p.1 ≠ p.2 ∧ G.color p.1 p.2 = c then 1/(Fintype.card V : ℝ)^2 else 0

private theorem coefficient_nonneg (G : FiniteCover V) (c : Bool) (p : V × V) :
    0 ≤ coefficient G c p := by unfold coefficient; split <;> positivity

/-- The empirical pair law of each color, with one atom per ordered
distinct pair and normalization by the square of the order. -/
noncomputable def empiricalLaw (G : FiniteCover V) (c : Bool) : FiniteMeasure Weight :=
  ⟨Measure.sum (fun p : V × V => ENNReal.ofReal (coefficient G c p) • Measure.dirac (point G p)), by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun p _ => by simp⟩

theorem empiricalLaw_integral (G : FiniteCover V) (c : Bool) (f : Weight → ℝ) :
    (∫ w, f w ∂(empiricalLaw G c : Measure Weight)) =
      pairAverage (fun u v => if u ≠ v ∧ G.color u v = c then f (point G (u,v)) else 0) := by
  change (∫ w, f w ∂Measure.sum (fun p : V × V =>
    ENNReal.ofReal (coefficient G c p) • Measure.dirac (point G p))) = _
  rw [integral_sum_dirac (fun p => ENNReal.ofReal_ne_top), tsum_fintype, pairAverage_eq_pair_sum]
  simp only [ENNReal.toReal_ofReal (coefficient_nonneg G c _), smul_eq_mul, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p.1 ≠ p.2 ∧ G.color p.1 p.2 = c <;> simp [coefficient,h,one_div,mul_comm]

theorem mass_eq_integral_one (ν : FiniteMeasure Weight) :
    (ν.mass : ℝ) = ∫ _ : Weight, (1:ℝ) ∂(ν : Measure Weight) := by
  rw [integral_const, smul_eq_mul, mul_one]
  unfold Measure.real
  rw [← FiniteMeasure.ennreal_mass (μ := ν)]
  exact (ENNReal.coe_toReal _).symm

theorem empiricalLaw_mass_le_one [Nonempty V] (G : FiniteCover V) (c : Bool) :
    ((empiricalLaw G c).mass : ℝ) ≤ 1 := by
  rw [mass_eq_integral_one, empiricalLaw_integral]
  have h : pairAverage (fun _ _ : V => (1:ℝ)) = 1 := by simp [pairAverage]
  apply le_trans _ h.le
  apply pairAverage_mono
  intro u v
  split <;> norm_num

end FiniteCoverStatistics

namespace FeasibleDecoratedModel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ}
variable {color : Ω × Ω × Ω → Bool} {weight : Ω × Ω × Ω → ℝ}
variable (M : FeasibleDecoratedModel μ q color weight)

open FiniteCoverStatistics

noncomputable def powerObservation (c : Bool) (k : ℕ) : EdgeObservation Ω :=
  M.coloredObservation c (fun w => w^k) (measurable_id.pow_const k)
    (fun w h₀ h₁ => ⟨pow_nonneg h₀ _,pow_le_one₀ h₀ h₁⟩)

theorem powerObservation_mean (c : Bool) (k : ℕ) :
    (M.powerObservation c k).mean μ = ∫ w : Weight, (w:ℝ)^k ∂(M.compactColorWeightLaw c : Measure Weight) := by
  rw [show (M.powerObservation c k).mean μ = (∫ w : ℝ, w^k ∂colorWeightLaw μ color weight c) from
    M.coloredObservation_mean c _ _ _, ← M.compactColorWeightLaw_pushforward]
  unfold Compact.edgeMeasure
  exact integral_map measurable_subtype_coe.aemeasurable (measurable_id.pow_const k).aestronglyMeasurable

theorem compactColorWeightLaw_mass_le_one (c : Bool) : ((M.compactColorWeightLaw c).mass : ℝ) ≤ 1 := by
  rw [mass_eq_integral_one]
  simpa only [M.powerObservation_mean c 0,pow_zero] using ((M.powerObservation c 0).mean_bounded μ).2

omit [IsProbabilityMeasure μ] in
private theorem powerObservation_empiricalLaw {V : Type*} [LinearOrder V] [Fintype V]
    {x : SeedIndex V → Ω} (hx : ValidDraw q color weight x) (c : Bool) (k : ℕ) :
    (∫ w : Weight, (w:ℝ)^k ∂(empiricalLaw (M.cover_of_draw hx) c : Measure Weight)) =
      (M.powerObservation c k).offDiagonalMean x := by
  rw [empiricalLaw_integral]
  unfold EdgeObservation.offDiagonalMean
  congr 1
  funext u v
  by_cases h : u = v
  · simp [h]
  · simp [h, powerObservation, coloredObservation, point, cover_of_draw]

include M

/-- High-degree moments can be sampled together with the monochromatic
cover constraints. Each moment uses the same realized cover. -/
theorem exists_moment_sample {V : Type*} [LinearOrder V] [Fintype V] [Nonempty V] (m : ℕ) :
    ∃ G : FiniteCover V,
      (∀ u v, u ≠ v → G.color u v = true → G.weight u v ≤ q) ∧
      ∀ (c : Bool) (k : Fin (m+1)), abs (
        (∫ w : Weight, (w:ℝ)^(k:ℕ) ∂(empiricalLaw G c : Measure Weight)) -
        (∫ w : Weight, (w:ℝ)^(k:ℕ) ∂(M.compactColorWeightLaw c : Measure Weight))) ≤
          √(16*(m+1)/(Fintype.card V : ℝ))+loopDensity V := by
  let family (r : Bool × Fin (m+1)) := M.powerObservation r.1 r.2.val
  obtain ⟨x,hx,he⟩ := exists_observations_close μ family (M.draw_valid (V := V))
  refine ⟨M.cover_of_draw hx,hx.cap,fun c k => ?_⟩
  rw [M.powerObservation_empiricalLaw hx c k.val, ← M.powerObservation_mean c k.val]
  have hcount : (8:ℝ)*(Fintype.card (Bool × Fin (m+1)) : ℝ) = 16*(m+1) := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_add, Nat.cast_one]
    ring
  rw [hcount] at he
  exact he (c,k)

#print axioms exists_moment_sample

end FeasibleDecoratedModel

end Jacobson.EffectiveSupport.Sampling

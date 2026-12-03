import Jacobson.EffectiveSupportBudget
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set

namespace Jacobson.EffectiveSupport

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Weights of a sampled triangle, with the tight-triangle constraints on a
set of full packing measure. -/
structure TightWeights (ν : Measure Ω) where
  a : Ω → ℝ
  b : Ω → ℝ
  c : Ω → ℝ
  meas_a : Measurable a
  meas_b : Measurable b
  meas_c : Measurable c
  tight : ∀ᵐ ω ∂ν, 0 ≤ a ω ∧ 0 ≤ b ω ∧ 0 ≤ c ω ∧ a ω+b ω+c ω = 1

namespace TightWeights

variable {ν : Measure Ω} (w : TightWeights ν)

def defectFunction (ω : Ω) : ℝ := defect (w.a ω) (w.b ω) (w.c ω)

noncomputable def highFunction (ω : Ω) : ℝ := highCount (w.a ω) (w.b ω) (w.c ω)

noncomputable def supportFunction (q : ℝ) (ω : Ω) : ℝ := extraSupport (1-q) (w.a ω) (w.b ω) (w.c ω) + 2

theorem measurable_high {f : Ω → ℝ} (hm : Measurable f) :
    Measurable (fun ω => high (f ω)) := by
  classical
  unfold high
  exact Measurable.ite (measurableSet_le measurable_const hm) measurable_const measurable_const

theorem measurable_clipped {f : Ω → ℝ} (hm : Measurable f) (d : ℝ) :
    Measurable (fun ω => clipped d (f ω)) :=
  (hm.div_const d).min measurable_const

theorem measurable_variance {f : Ω → ℝ} (hm : Measurable f) :
    Measurable (fun ω => variance (f ω)) :=
  hm.mul (measurable_const.sub hm)

theorem integrable_bounded [IsFiniteMeasure ν] {f : Ω → ℝ} {C : ℝ}
    (hm : Measurable f) (h : ∀ᵐ ω ∂ν, 0 ≤ f ω ∧ f ω ≤ C) : Integrable f ν := by
  apply (integrable_const C).mono' hm.aestronglyMeasurable
  filter_upwards [h] with ω hω
  simpa [Real.norm_eq_abs, abs_of_nonneg hω.1] using hω.2

theorem variance_bounds {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) :
    0 ≤ variance a ∧ variance a ≤ 1 := by
  unfold variance
  exact ⟨mul_nonneg h₀ (sub_nonneg.mpr h₁),
    (show a*(1-a) ≤ a by nlinarith only [sq_nonneg a]).trans h₁⟩

theorem defect_integrable [IsFiniteMeasure ν] : Integrable w.defectFunction ν := by
  apply integrable_bounded (C := 3)
  · exact ((measurable_variance w.meas_a).add (measurable_variance w.meas_b)).add
        (measurable_variance w.meas_c)
  · filter_upwards [w.tight] with ω ht
    obtain ⟨ha, hb, hc, hs⟩ := ht
    have h₁ := variance_bounds ha (by linarith only [hb, hc, hs])
    have h₂ := variance_bounds hb (by linarith only [ha, hc, hs])
    have h₃ := variance_bounds hc (by linarith only [ha, hb, hs])
    unfold defectFunction defect
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

theorem high_integrable [IsFiniteMeasure ν] : Integrable w.highFunction ν := by
  apply integrable_bounded (C := 3)
  · exact ((measurable_high w.meas_a).add (measurable_high w.meas_b)).add
        (measurable_high w.meas_c)
  · filter_upwards [w.tight] with ω ht
    obtain ⟨ha, hb, hc, hs⟩ := ht
    rcases highCount_classify ha hb hc hs with h | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ <;>
      unfold highFunction <;> rw [h] <;> norm_num

theorem support_integrable [IsFiniteMeasure ν] {q : ℝ} (hq : q < 1) :
    Integrable (w.supportFunction q) ν := by
  have hd : 0 < 1-q := by linarith
  apply integrable_bounded (C := 3)
  · have h := ((measurable_clipped w.meas_a (1-q)).add (measurable_clipped w.meas_b (1-q))).add
        (measurable_clipped w.meas_c (1-q))
    exact (h.sub_const 2).add_const 2
  · filter_upwards [w.tight] with ω ht
    obtain ⟨ha, hb, hc, _⟩ := ht
    have hx (x : ℝ) (h : 0 ≤ x) : 0 ≤ clipped (1-q) x ∧ clipped (1-q) x ≤ 1 :=
      ⟨le_min (div_nonneg h hd.le) zero_le_one, min_le_right _ _⟩
    have h₁ := hx (w.a ω) ha
    have h₂ := hx (w.b ω) hb
    have h₃ := hx (w.c ω) hc
    unfold supportFunction extraSupport
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

theorem highFunction_ge_one : ∀ᵐ ω ∂ν, 1 ≤ w.highFunction ω := by
  filter_upwards [w.tight] with ω ht
  obtain ⟨ha, hb, hc, hs⟩ := ht
  rcases highCount_classify ha hb hc hs with h | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ <;>
    unfold highFunction <;> rw [h] <;> norm_num

end TightWeights

/-- Integration gives the joint high-edge and clipped-weight budget from the
already-defined tight packing measures. Edge-to-triangle marginal equalities
are required separately when identifying these integrals with edge densities. -/
theorem packedBudget_of_measures {ΩR ΩB : Type*} [MeasurableSpace ΩR] [MeasurableSpace ΩB]
    {νR : Measure ΩR} {νB : Measure ΩB} [IsFiniteMeasure νR] [IsFiniteMeasure νB]
    (red : TightWeights νR) (blue : TightWeights νB) {q t : ℝ}
    (hq₀ : 9/10 ≤ q) (hq₁ : q < 1)
    (hred : νR.real univ = t) (hblue : νB.real univ = t)
    (hcap : ∀ᵐ ω ∂νB, blue.a ω ≤ q ∧ blue.b ω ≤ q ∧ blue.c ω ≤ q) :
    PackedBudget q t (∫ ω, red.defectFunction ω ∂νR) (∫ ω, blue.defectFunction ω ∂νB)
      (∫ ω, red.highFunction ω ∂νR) (∫ ω, blue.highFunction ω ∂νB)
      (∫ ω, blue.supportFunction q ω ∂νB) := by
  have hR₀ : 0 ≤ ∫ ω, red.defectFunction ω ∂νR := by
    apply integral_nonneg_of_ae
    filter_upwards [red.tight] with ω ht
    obtain ⟨ha, hb, hc, hs⟩ := ht
    change (0:ℝ) ≤ defect (red.a ω) (red.b ω) (red.c ω)
    have hRed := redTightBudget ha hb hc hs
    rcases highCount_classify ha hb hc hs with h | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ <;>
      rw [h] at hRed <;> linarith only [hRed]
  have hB₀ := integral_mono_ae (integrable_const (1:ℝ)) blue.high_integrable blue.highFunction_ge_one
  rw [integral_const, hblue, smul_eq_mul, mul_one] at hB₀
  have hS₀ : ∀ᵐ ω ∂νB, 2 ≤ blue.supportFunction q ω := by
    filter_upwards [blue.tight, hcap] with ω ht h
    obtain ⟨ha, hb, hc, hs⟩ := ht
    obtain ⟨haq, hbq, hcq⟩ := h
    have he := extraSupport_nonneg hq₀ hq₁ ha hb hc hs haq hbq hcq
    unfold TightWeights.supportFunction
    linarith only [he]
  have hS := integral_mono_ae (integrable_const (2:ℝ)) (blue.support_integrable hq₁) hS₀
  rw [integral_const, hblue, smul_eq_mul, mul_comm t] at hS
  have hCountR : ∀ᵐ ω ∂νR, red.highFunction ω ≤ 1+3*red.defectFunction ω := by
    filter_upwards [red.tight] with ω ht
    obtain ⟨ha, hb, hc, hs⟩ := ht
    show highCount (red.a ω) (red.b ω) (red.c ω) ≤ 1+3*defect (red.a ω) (red.b ω) (red.c ω)
    linarith only [redTightBudget ha hb hc hs]
  have hRedIntegrable : Integrable (fun ω => 1+3*red.defectFunction ω) νR :=
    (integrable_const (1:ℝ)).add (red.defect_integrable.const_mul 3)
  have hRedResult := integral_mono_ae red.high_integrable hRedIntegrable hCountR
  rw [integral_add (integrable_const (1:ℝ)) (red.defect_integrable.const_mul 3),
    integral_const, hred, smul_eq_mul, mul_one, integral_const_mul] at hRedResult
  let ℓ : ΩB → ℝ := fun ω => gamma q*(blue.supportFunction q ω-2) + beta q*(blue.highFunction ω-1)
  let r : ΩB → ℝ := fun ω => blue.defectFunction ω - 2*q*(1-q)
  have hCountB : ∀ᵐ ω ∂νB, ℓ ω ≤ r ω := by
    filter_upwards [blue.tight, hcap] with ω ht h
    obtain ⟨ha, hb, hc, hs⟩ := ht
    obtain ⟨haq, hbq, hcq⟩ := h
    dsimp [ℓ, r, TightWeights.supportFunction, TightWeights.highFunction, TightWeights.defectFunction]
    rw [add_sub_cancel_right]
    exact blueTightBudget ha hb hc hs hq₀ hq₁ haq hbq hcq
  have hi₁ : Integrable (fun ω => blue.supportFunction q ω-2) νB :=
    (blue.support_integrable hq₁).sub (integrable_const (2:ℝ))
  have hi₂ : Integrable (fun ω => blue.highFunction ω-1) νB :=
    blue.high_integrable.sub (integrable_const (1:ℝ))
  have hℓ : Integrable ℓ νB := (hi₁.const_mul _).add (hi₂.const_mul _)
  have hr : Integrable r νB := blue.defect_integrable.sub (integrable_const _)
  have hBlueResult := integral_mono_ae hℓ hr hCountB
  dsimp [ℓ, r] at hBlueResult
  rw [integral_add (hi₁.const_mul _) (hi₂.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_sub (blue.support_integrable hq₁) (integrable_const (2:ℝ)),
    integral_sub blue.high_integrable (integrable_const (1:ℝ)),
    integral_sub blue.defect_integrable (integrable_const _)] at hBlueResult
  simp only [integral_const, hblue, smul_eq_mul, mul_one] at hBlueResult
  refine ⟨hR₀, hB₀, hS, by linarith only [hRedResult], ?_⟩
  nlinarith only [hBlueResult]

#print axioms packedBudget_of_measures

end Jacobson.EffectiveSupport

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Complementary slackness for finite measures after taking the limit. -/

namespace Jacobson.TightMeasure

open MeasureTheory

abbrev Triple := ℝ × ℝ × ℝ

def first (x : Triple) : ℝ := x.1
def second (x : Triple) : ℝ := x.2.1
def third (x : Triple) : ℝ := x.2.2

theorem measurable_first : Measurable first := measurable_fst
theorem measurable_second : Measurable second := measurable_fst.comp measurable_snd
theorem measurable_third : Measurable third := measurable_snd.comp measurable_snd

noncomputable def marginal (τ : Measure Triple) : Measure ℝ :=
  (Measure.map first τ + Measure.map second τ) + Measure.map third τ

def totalWeight (x : Triple) : ℝ := first x + second x + third x

/-- Zero integral of the nonnegative triangle slack implies tightness almost everywhere. -/
theorem ae_tight_of_zero_triangle_slack (τ : Measure Triple)
    (hfeas : ∀ᵐ x ∂τ, 1 ≤ totalWeight x)
    (hint : Integrable (fun x => totalWeight x - 1) τ)
    (hzero : (∫ x, (totalWeight x - 1) ∂τ) = 0) :
    ∀ᵐ x ∂τ, totalWeight x = 1 := by
  have hn : 0 ≤ᵐ[τ] (fun x => totalWeight x - 1) :=
    hfeas.mono fun x hx => sub_nonneg.mpr hx
  have he := (integral_eq_zero_iff_of_nonneg_ae hn hint).mp hzero
  exact he.mono fun x hx => sub_eq_zero.mp hx

/-- If the edge measure dominates the load marginal, and the uncovered
part has vanishing weight integral, all integrable Borel tests that vanish
at zero agree on the two measures. -/
theorem edge_integral_eq_load_integral (μ ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ν ≤ μ) (h0 : ∀ᵐ x ∂(μ - ν), 0 ≤ x)
    (hx : Integrable id (μ - ν)) (hzero : (∫ x, x ∂(μ - ν)) = 0)
    {f : ℝ → ℝ} (hf : Integrable f μ) (hf0 : f 0 = 0) :
    (∫ x, f x ∂μ) = ∫ x, f x ∂ν := by
  let δ := μ - ν
  have hadd : δ + ν = μ := Measure.sub_add_cancel_of_le hν
  have hδ : δ ≤ μ := by
    rw [← hadd]
    exact Measure.le_add_right le_rfl
  have hδ0 : ∀ᵐ x ∂δ, x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (f := id) h0 hx).mp hzero
  have hfδ : f =ᵐ[δ] 0 := hδ0.mono fun x hx => by simp [hx, hf0]
  calc
    (∫ x, f x ∂μ) = ∫ x, f x ∂(δ + ν) := by rw [hadd]
    _ = (∫ x, f x ∂δ) + ∫ x, f x ∂ν :=
      integral_add_measure (hf.mono_measure hδ) (hf.mono_measure hν)
    _ = ∫ x, f x ∂ν := by rw [integral_congr_ae hfδ]; simp

/-- Three pushforward marginals, with the exact normalization of (3). -/
theorem marginal_integral (τ : Measure Triple) {f : ℝ → ℝ}
    (hf : Measurable f) (hi : Integrable f (marginal τ)) :
    (∫ x, f x ∂(marginal τ)) =
      ∫ x, (f (first x) + f (second x) + f (third x)) ∂τ := by
  unfold marginal at hi ⊢
  obtain ⟨h₁₂, h₃⟩ := integrable_add_measure.mp hi
  obtain ⟨h₁, h₂⟩ := integrable_add_measure.mp h₁₂
  have hif := h₁.comp_measurable measurable_first
  have his := h₂.comp_measurable measurable_second
  have hit := h₃.comp_measurable measurable_third
  rw [integral_add_measure h₁₂ h₃, integral_add_measure h₁ h₂]
  rw [integral_map measurable_first.aemeasurable hf.aestronglyMeasurable,
    integral_map measurable_second.aemeasurable hf.aestronglyMeasurable,
    integral_map measurable_third.aemeasurable hf.aestronglyMeasurable]
  have hif' : Integrable (fun x => f (first x)) τ := hif
  have his' : Integrable (fun x => f (second x)) τ := his
  have hit' : Integrable (fun x => f (third x)) τ := hit
  have hsum : (∫ x, (f (first x) + f (second x)) ∂τ) =
      (∫ x, f (first x) ∂τ) + ∫ x, f (second x) ∂τ := by
    simpa only [Pi.add_apply] using integral_add hif' his'
  rw [← hsum]
  simpa only [Pi.add_apply] using (integral_add (hif'.add his') hit').symm

/-- The tight edge marginal identity in the manuscript, valid for Borel
tests, including endpoint indicators. -/
theorem tight_edge_marginal_integral (μ : Measure ℝ) (τ : Measure Triple)
    [IsFiniteMeasure τ] (hdom : marginal τ ≤ μ)
    (hn : ∀ᵐ x ∂(μ - marginal τ), 0 ≤ x)
    (hi : Integrable id (μ - marginal τ))
    (hgap : (∫ x, x ∂(μ - marginal τ)) = 0)
    {f : ℝ → ℝ} (hfm : Measurable f) (hf : Integrable f μ) (hf0 : f 0 = 0) :
    (∫ x, f x ∂μ) = ∫ x, (f (first x) + f (second x) + f (third x)) ∂τ := by
  have : IsFiniteMeasure (marginal τ) := by
    unfold marginal
    infer_instance
  exact (edge_integral_eq_load_integral μ (marginal τ) hdom hn hi hgap hf hf0).trans
    (marginal_integral τ hfm (hf.mono_measure hdom))

end Jacobson.TightMeasure



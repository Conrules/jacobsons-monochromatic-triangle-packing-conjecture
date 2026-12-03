import Jacobson.EffectiveSupportPackingLaw

namespace Jacobson.EffectiveSupport.CompactPacking

open MeasureTheory Filter Set
open Jacobson.WeightLimits
open scoped Topology NNReal

private theorem mass_mono {Z : Type*} [MeasurableSpace Z] {μ ν : FiniteMeasure Z}
    (h : (μ : Measure Z) ≤ (ν : Measure Z)) : μ.mass ≤ ν.mass := by
  apply ENNReal.coe_le_coe.mp
  rw [FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass]
  exact h _

private theorem map_mass {Z Z' : Type*} [MeasurableSpace Z] [MeasurableSpace Z']
    (τ : FiniteMeasure Z) {f : Z → Z'} (hf : Measurable f) :
    (τ.map f).mass = τ.mass := by
  apply ENNReal.coe_inj.mp
  rw [FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass, FiniteMeasure.toMeasure_map,
    Measure.map_apply hf MeasurableSet.univ, preimage_univ]

private theorem mass_bounds {edge δ : FiniteMeasure Weight} {τ : FiniteMeasure Weights}
    (h : edge = loaded τ + δ) : δ.mass ≤ edge.mass ∧ τ.mass ≤ edge.mass := by
  refine ⟨mass_mono ?_,?_⟩
  · rw [h,FiniteMeasure.toMeasure_add]
    exact Measure.le_add_left le_rfl
  · have h₁ : Measurable w₁ := measurable_fst
    rw [← map_mass τ h₁]
    apply mass_mono
    rw [h,loaded]
    simp only [FiniteMeasure.toMeasure_add]
    exact ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)).trans
      (Measure.le_add_right le_rfl)

/-- Close the weak-limit packing step for actual finite LP witnesses.
The sole convergence hypotheses are those of the sampled edge law,
the normalized packing values, and the normalized LP deficit. -/
theorem exists_tight_limit_of_finite_lp {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (χ : ∀ n, Coloring (V n)) (c : Color)
    (w : ∀ n, Edge (V n) → Weight) (x : ∀ n, Triangle (V n) → ℝ)
    (ρ : ℕ → ℝ≥0) (edgeLimit : FiniteMeasure Weight)
    (hx : ∀ n, IsFractionalPacking (χ n) c (x n))
    (hw : ∀ n, IsFractionalCover (χ n) c (fun e => (w n e:ℝ)))
    (hEdge : Tendsto (fun n => coloredEdgeLaw (χ n) c (w n) (ρ n)) atTop (𝓝 edgeLimit))
    (t C : ℝ≥0) (hC : ∀ n, (coloredEdgeLaw (χ n) c (w n) (ρ n)).mass ≤ C)
    (hPack : Tendsto (fun n => (ρ n:ℝ)*packingMass (x n)) atTop (𝓝 (t:ℝ)))
    (hDeficit : Tendsto (fun n => (ρ n:ℝ)*
      (coverMass (fun e => (w n e:ℝ))-packingMass (x n))) atTop (𝓝 0)) :
    ∃ τ : FiniteMeasure Weights, ∃ δ : FiniteMeasure Weight,
      edgeLimit = loaded τ + δ ∧ τ.mass = t ∧
      (∀ᵐ a ∂(δ : Measure Weight), a = zeroWeight) ∧
      ∀ᵐ a ∂(τ : Measure Weights), wSum a = 1 := by
  let edge (n : ℕ) := coloredEdgeLaw (χ n) c (w n) (ρ n)
  let missing (n : ℕ) := missingLaw (χ n) c (w n) (x n) (ρ n)
  let triangles (n : ℕ) := triangleLaw (w n) (x n) (ρ n)
  have hDecomp (n : ℕ) : edge n = loaded (triangles n) + missing n :=
    decompose_edgeLaw (w n) (ρ n) (hx n)
  have hMissing (n : ℕ) : (missing n).mass ≤ C := (mass_bounds (hDecomp n)).1.trans (hC n)
  have hTriangle (n : ℕ) : (triangles n).mass ≤ C := (mass_bounds (hDecomp n)).2.trans (hC n)
  have hMass : Tendsto (fun n => (triangles n).mass) atTop (𝓝 t) := by
    apply NNReal.tendsto_coe.1
    simpa only [triangles, triangleLaw_mass _ _ _ (hx _).1] using hPack
  have hMissing₀ (n : ℕ) : 0 ≤ ∫ w : Weight, (w:ℝ) ∂(missing n : Measure Weight) :=
    integral_nonneg fun w => w.property.1
  have hTriangle₀ (n : ℕ) : 0 ≤ ∫ p : Weights, |wSum p-1| ∂(triangles n : Measure Weights) :=
    integral_nonneg fun _ => abs_nonneg _
  have hDeficit' (n : ℕ) :=
    slack_integrals_eq_deficit (w n) (ρ n) (hx n) (hw n)
  have hMissingLim : Tendsto (fun n => ∫ w : Weight, (w:ℝ) ∂(missing n : Measure Weight)) atTop (𝓝 0) := by
    apply squeeze_zero hMissing₀ _ hDeficit
    intro n
    have hi := hDeficit' n
    change _ + (∫ p : Weights, |wSum p-1| ∂(triangles n : Measure Weights)) = _ at hi
    linarith only [hi, hTriangle₀ n]
  have hTriangleLim : Tendsto (fun n => ∫ p : Weights, |wSum p-1| ∂(triangles n : Measure Weights))
      atTop (𝓝 0) := by
    apply squeeze_zero hTriangle₀ _ hDeficit
    intro n
    have hi := hDeficit' n
    change (∫ w : Weight, (w:ℝ) ∂(missing n : Measure Weight)) + _ = _ at hi
    linarith only [hi,hMissing₀ n]
  exact exists_tight_weak_limit edge missing triangles edgeLimit hEdge t C
    hMissing hTriangle hMass hDecomp hMissingLim hTriangleLim

#print axioms exists_tight_limit_of_finite_lp

end Jacobson.EffectiveSupport.CompactPacking

import Jacobson.EffectiveSupportKernelExclusion
import Jacobson.WeightLimits

namespace Jacobson.EffectiveSupport

open MeasureTheory Set
open Jacobson.TightMeasure

namespace Compact

open Jacobson.WeightLimits

noncomputable def edgeMeasure (ν : FiniteMeasure Weight) : Measure ℝ :=
  Measure.map Subtype.val (ν : Measure Weight)

def realTriangle (x : Weights) : Triple :=
  ((w₁ x : ℝ),(w₂ x : ℝ),(w₃ x : ℝ))

private theorem realTriangle_measurable : Measurable realTriangle :=
  (measurable_subtype_coe.comp measurable_fst).prodMk
    ((measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)))

noncomputable def triangleMeasure (τ : FiniteMeasure Weights) : Measure Triple :=
  Measure.map realTriangle (τ : Measure Weights)

instance (τ : FiniteMeasure Weights) : IsFiniteMeasure (triangleMeasure τ) := by
  unfold triangleMeasure
  infer_instance

theorem triangle_mass (τ : FiniteMeasure Weights) :
    (triangleMeasure τ).real univ = (τ.mass : ℝ) := by
  unfold triangleMeasure Measure.real
  rw [Measure.map_apply realTriangle_measurable MeasurableSet.univ, preimage_univ,
    ← FiniteMeasure.ennreal_mass (μ := τ)]
  exact ENNReal.coe_toReal _

theorem edge_add (μ ν : FiniteMeasure Weight) :
    edgeMeasure (μ+ν) = edgeMeasure μ+edgeMeasure ν := by
  unfold edgeMeasure
  rw [FiniteMeasure.toMeasure_add, Measure.map_add _ _ measurable_subtype_coe]

theorem marginal_triangle (τ : FiniteMeasure Weights) :
    marginal (triangleMeasure τ) = edgeMeasure (loaded τ) := by
  have h₁ : Measurable w₁ := measurable_fst
  have h₂ : Measurable w₂ := measurable_fst.comp measurable_snd
  have h₃ : Measurable w₃ := measurable_snd.comp measurable_snd
  unfold marginal triangleMeasure edgeMeasure loaded
  simp only [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_map,
    Measure.map_add _ _ measurable_subtype_coe,
    Measure.map_map measurable_subtype_coe h₁, Measure.map_map measurable_subtype_coe h₂,
    Measure.map_map measurable_subtype_coe h₃,
    Measure.map_map measurable_first realTriangle_measurable,
    Measure.map_map measurable_second realTriangle_measurable,
    Measure.map_map measurable_third realTriangle_measurable]
  rfl

/-- Push the compact weak-limit decomposition to the real measures used
in the capped triangle argument. -/
theorem tightData_of_decomposition
    (edge δ : FiniteMeasure Weight) (τ : FiniteMeasure Weights) {upper : ℝ}
    (hdecomp : edge = loaded τ + δ)
    (hzero : ∀ᵐ w ∂(δ : Measure Weight), w = zeroWeight)
    (htight : ∀ᵐ x ∂(τ : Measure Weights), wSum x = 1)
    (hbound : ∀ᵐ w ∂edgeMeasure edge, 0 ≤ w ∧ w ≤ upper) :
    TightMarginalData (edgeMeasure edge) (triangleMeasure τ) upper := by
  have hdecomp' : edgeMeasure edge = marginal (triangleMeasure τ) + edgeMeasure δ := by
    rw [hdecomp, edge_add, marginal_triangle]
  have hma : Measurable totalWeight :=
    (measurable_first.add measurable_second).add measurable_third
  have ht : ∀ᵐ x ∂triangleMeasure τ, totalWeight x = 1 :=
    (ae_map_iff realTriangle_measurable.aemeasurable (measurableSet_eq_fun hma measurable_const)).2 htight
  have hδ : ∀ᵐ w ∂edgeMeasure δ, w = (0:ℝ) := by
    apply (ae_map_iff measurable_subtype_coe.aemeasurable
      (measurableSet_eq_fun measurable_id measurable_const)).2
    exact hzero.mono fun w hw => congrArg Subtype.val hw
  have hdom : marginal (triangleMeasure τ) ≤ edgeMeasure edge := by
    rw [hdecomp']
    exact Measure.le_add_right le_rfl
  have hsub : edgeMeasure edge - marginal (triangleMeasure τ) ≤ edgeMeasure δ := by
    apply Measure.sub_le_of_le_add
    rw [add_comm, ← hdecomp']
  have hgap : (∫ w, w ∂(edgeMeasure edge - marginal (triangleMeasure τ))) = 0 := by
    rw [integral_congr_ae (ae_mono hsub hδ), integral_zero]
  have hslack : (∫ x, (totalWeight x-1) ∂triangleMeasure τ) = 0 := by
    rw [integral_congr_ae (ht.mono fun x hx => sub_eq_zero.mpr hx), integral_zero]
  exact ⟨hbound,ht.mono fun _ hx => hx.ge,hslack,hdom,hgap⟩

end Compact

namespace Sampling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℝ}
variable {color : Ω × Ω × Ω → Bool} {weight : Ω × Ω × Ω → ℝ}

theorem FeasibleDecoratedModel.colorWeightLaw_bounds (M : FeasibleDecoratedModel μ q color weight)
    (c : Bool) : ∀ᵐ w ∂colorWeightLaw μ color weight c, 0 ≤ w ∧ w ≤ (if c then q else 1) := by
  let S : Set (Fin 3 → Ω) := {x | color (tripleSeed x) = c}
  have hS : MeasurableSet S := measurableSet_eq_fun
    (M.color_measurable.comp measurable_tripleSeed) measurable_const
  have hW : Measurable (fun x : Fin 3 → Ω => weight (tripleSeed x)) :=
    M.weight_measurable.comp measurable_tripleSeed
  have hI : MeasurableSet {x : ℝ | 0 ≤ x ∧ x ≤ (if c then q else 1)} := measurableSet_Icc
  apply (ae_map_iff hW.aemeasurable hI).2
  apply (ae_restrict_iff' hS).2
  filter_upwards [M.cap] with x hx hc
  cases c with
  | false => exact M.weight_bound (tripleSeed x)
  | true => exact ⟨(M.weight_bound (tripleSeed x)).1,hx hc⟩

theorem FeasibleDecoratedModel.tightData_of_compact_decomposition
    (M : FeasibleDecoratedModel μ q color weight) (c : Bool)
    (edge δ : FiniteMeasure Jacobson.WeightLimits.Weight)
    (τ : FiniteMeasure Jacobson.WeightLimits.Weights)
    (hlaw : Compact.edgeMeasure edge = colorWeightLaw μ color weight c)
    (hdecomp : edge = Jacobson.WeightLimits.loaded τ + δ)
    (hzero : ∀ᵐ w ∂(δ : Measure Jacobson.WeightLimits.Weight), w = Jacobson.WeightLimits.zeroWeight)
    (htight : ∀ᵐ x ∂(τ : Measure Jacobson.WeightLimits.Weights), Jacobson.WeightLimits.wSum x = 1) :
    TightMarginalData (colorWeightLaw μ color weight c) (Compact.triangleMeasure τ)
      (if c then q else 1) := by
  rw [← hlaw]
  apply Compact.tightData_of_decomposition edge δ τ hdecomp hzero htight
  rw [hlaw]
  exact M.colorWeightLaw_bounds c

private def compactWeight (M : FeasibleDecoratedModel μ q color weight)
    (u : Fin 3 → Ω) : Jacobson.WeightLimits.Weight :=
  ⟨weight (tripleSeed u), M.weight_bound _⟩

private theorem compactWeight_measurable (M : FeasibleDecoratedModel μ q color weight) :
    Measurable (compactWeight M) :=
  (M.weight_measurable.comp measurable_tripleSeed).subtype_mk

/-- The compact and real versions of a color's law are pushforwards of the
same restricted seed law. -/
noncomputable def FeasibleDecoratedModel.compactColorWeightLaw [IsProbabilityMeasure μ]
    (M : FeasibleDecoratedModel μ q color weight) (c : Bool) :
    FiniteMeasure Jacobson.WeightLimits.Weight :=
  ⟨((seedLaw μ (Fin 3)).restrict {x | color (tripleSeed x) = c}).map (compactWeight M),
    inferInstance⟩

theorem FeasibleDecoratedModel.compactColorWeightLaw_pushforward [IsProbabilityMeasure μ]
    (M : FeasibleDecoratedModel μ q color weight) (c : Bool) :
    Compact.edgeMeasure (M.compactColorWeightLaw c) = colorWeightLaw μ color weight c := by
  unfold Compact.edgeMeasure FeasibleDecoratedModel.compactColorWeightLaw colorWeightLaw
  change Measure.map Subtype.val
      (Measure.map (compactWeight M) ((seedLaw μ (Fin 3)).restrict {x | color (tripleSeed x) = c})) = _
  rw [Measure.map_map measurable_subtype_coe (compactWeight_measurable M)]
  rfl

open Jacobson.WeightLimits Filter
open scoped Topology NNReal

/-- A convergent nearly complementary sequence for one color furnishes
the real tight measure on the same seed model's edge law. -/
theorem FeasibleDecoratedModel.exists_tight_data_of_approximations [IsProbabilityMeasure μ]
    (M : FeasibleDecoratedModel μ q color weight) (c : Bool)
    (edges missing : ℕ → FiniteMeasure Weight) (triangles : ℕ → FiniteMeasure Weights)
    (hEdge : Tendsto edges atTop (𝓝 (M.compactColorWeightLaw c)))
    (t C : ℝ≥0) (hMissing : ∀ n, (missing n).mass ≤ C) (hTriangles : ∀ n, (triangles n).mass ≤ C)
    (hmass : Tendsto (fun n => (triangles n).mass) atTop (𝓝 t))
    (hdecomp : ∀ n, edges n = loaded (triangles n) + missing n)
    (hEdgeGap : Tendsto (fun n => ∫ w : Weight, (w : ℝ) ∂(missing n : Measure Weight)) atTop (𝓝 0))
    (hTriangleGap : Tendsto (fun n => ∫ p : Weights, |wSum p - 1| ∂(triangles n : Measure Weights))
      atTop (𝓝 0)) :
    ∃ τ : FiniteMeasure Weights, (Compact.triangleMeasure τ).real univ = (t : ℝ) ∧
      TightMarginalData (colorWeightLaw μ color weight c) (Compact.triangleMeasure τ)
        (if c then q else 1) := by
  obtain ⟨τ,δ,hparts,ht,hzero,htight⟩ := exists_tight_weak_limit edges missing triangles
    (M.compactColorWeightLaw c) hEdge t C hMissing hTriangles hmass hdecomp hEdgeGap hTriangleGap
  refine ⟨τ,by rw [Compact.triangle_mass, ht],?_⟩
  exact M.tightData_of_compact_decomposition c (M.compactColorWeightLaw c) δ τ
    (M.compactColorWeightLaw_pushforward c) hparts hzero htight

#print axioms Compact.tightData_of_decomposition
#print axioms FeasibleDecoratedModel.colorWeightLaw_bounds
#print axioms FeasibleDecoratedModel.tightData_of_compact_decomposition
#print axioms FeasibleDecoratedModel.exists_tight_data_of_approximations

end Sampling

end Jacobson.EffectiveSupport

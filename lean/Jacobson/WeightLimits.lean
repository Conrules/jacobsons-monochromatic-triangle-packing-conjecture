import Jacobson.TightMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.UnitInterval

/-! Weak compactness of the three edge-weight measures in the complementary
slackness argument. The ultrafilter is used only to take a common weak limit. -/

namespace Jacobson.WeightLimits

open Set Filter MeasureTheory
open scoped Topology NNReal

abbrev Weight := ↥(Icc (0 : ℝ) 1)
abbrev Weights := Weight × Weight × Weight

def zeroWeight : Weight := ⟨0, by simp⟩

def w₁ (p : Weights) : Weight := p.1
def w₂ (p : Weights) : Weight := p.2.1
def w₃ (p : Weights) : Weight := p.2.2

def wSum (p : Weights) : ℝ := (w₁ p : ℝ) + w₂ p + w₃ p

noncomputable def loaded (ν : FiniteMeasure Weights) : FiniteMeasure Weight :=
  ν.map w₁ + ν.map w₂ + ν.map w₃

theorem loaded_continuous : Continuous loaded := by
  have h₁ : Continuous w₁ := continuous_fst
  have h₂ : Continuous w₂ := continuous_fst.comp continuous_snd
  have h₃ : Continuous w₃ := continuous_snd.comp continuous_snd
  exact ((FiniteMeasure.continuous_map h₁).add (FiniteMeasure.continuous_map h₂)).add
    (FiniteMeasure.continuous_map h₃)

private theorem compact_limit {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [T2Space A] [MeasurableSpace A] [BorelSpace A]
    (U : Ultrafilter ℕ) (μ : ℕ → FiniteMeasure A) (C : ℝ≥0)
    (hC : ∀ n, (μ n).mass ≤ C) :
    ∃ ν : FiniteMeasure A, Tendsto μ (↑U : Filter ℕ) (𝓝 ν) := by
  have hcompact := isCompact_setOfPred_finiteMeasure_le_of_compactSpace A C
  have hmem : {μ : FiniteMeasure A | μ.mass ≤ C} ∈ U.map μ := by
    change {n : ℕ | (μ n).mass ≤ C} ∈ (↑U : Filter ℕ)
    exact Filter.Eventually.of_forall hC
  obtain ⟨ν, _, hν⟩ := hcompact.ultrafilter_le_nhds' (U.map μ) hmem
  exact ⟨ν, hν⟩

/-- Suppose that an edge law is the weak limit of laws equipped with
packings whose two nonnegative slack terms tend to zero. The limiting
triangle and residual edge measures then exist and have exactly the
required supports. -/
theorem exists_tight_weak_limit (edges missing : ℕ → FiniteMeasure Weight)
    (triangles : ℕ → FiniteMeasure Weights) (edgeLimit : FiniteMeasure Weight)
    (hEdge : Tendsto edges atTop (𝓝 edgeLimit))
    (t C : ℝ≥0)
    (hMissing : ∀ n, (missing n).mass ≤ C)
    (hTriangles : ∀ n, (triangles n).mass ≤ C)
    (hmass : Tendsto (fun n => (triangles n).mass) atTop (𝓝 t))
    (hdecomp : ∀ n, edges n = loaded (triangles n) + missing n)
    (hEdgeGap : Tendsto (fun n => ∫ w : Weight, (w : ℝ) ∂(missing n : Measure Weight))
      atTop (𝓝 0))
    (hTriangleGap : Tendsto (fun n => ∫ p : Weights, |wSum p - 1| ∂(triangles n : Measure Weights))
      atTop (𝓝 0)) :
    ∃ τ : FiniteMeasure Weights, ∃ δ : FiniteMeasure Weight,
      edgeLimit = loaded τ + δ ∧ τ.mass = t ∧
      (∀ᵐ w ∂(δ : Measure Weight), w = zeroWeight) ∧
      ∀ᵐ p ∂(τ : Measure Weights), wSum p = 1 := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (↑U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨τ, hτ⟩ := compact_limit U triangles C hTriangles
  obtain ⟨δ, hδ⟩ := compact_limit U missing C hMissing
  have hloaded := loaded_continuous.continuousAt.tendsto.comp hτ
  have hsum : Tendsto (fun n => loaded (triangles n) + missing n) ↑U (𝓝 (loaded τ + δ)) :=
    hloaded.add hδ
  have hdecomp' : edges = fun n => loaded (triangles n) + missing n := funext hdecomp
  rw [← hdecomp'] at hsum
  have heq := tendsto_nhds_unique (hEdge.mono_left hU) hsum
  refine ⟨τ, δ, heq, ?_, ?_, ?_⟩
  · exact tendsto_nhds_unique (FiniteMeasure.continuous_mass.continuousAt.tendsto.comp hτ) (hmass.mono_left hU)
  · let test : C(Weight, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
    have hconv := (FiniteMeasure.continuous_integral_continuousMap test).continuousAt.tendsto.comp hδ
    have hzero : (∫ w : Weight, (w : ℝ) ∂(δ : Measure Weight)) = 0 :=
      tendsto_nhds_unique hconv (hEdgeGap.mono_left hU)
    have hpos : 0 ≤ᵐ[(δ : Measure Weight)] (fun w : Weight => (w : ℝ)) :=
      Filter.Eventually.of_forall fun w => w.property.1
    have hi : Integrable (fun w : Weight => (w : ℝ)) (δ : Measure Weight) :=
      test.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace test)
    have hae := (integral_eq_zero_iff_of_nonneg_ae hpos hi).mp hzero
    exact hae.mono fun w hw => Subtype.ext hw
  · let slack : C(Weights, ℝ) := ⟨fun p => |wSum p - 1|, by
      unfold wSum w₁ w₂ w₃
      fun_prop⟩
    have hconv := (FiniteMeasure.continuous_integral_continuousMap slack).continuousAt.tendsto.comp hτ
    have hzero : (∫ p : Weights, |wSum p - 1| ∂(τ : Measure Weights)) = 0 :=
      tendsto_nhds_unique hconv (hTriangleGap.mono_left hU)
    have hpos : 0 ≤ᵐ[(τ : Measure Weights)] (fun p : Weights => |wSum p - 1|) :=
      Filter.Eventually.of_forall fun p => abs_nonneg _
    have hi : Integrable (fun p : Weights => |wSum p - 1|) (τ : Measure Weights) :=
      slack.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace slack)
    have hae := (integral_eq_zero_iff_of_nonneg_ae hpos hi).mp hzero
    exact hae.mono fun p hp => sub_eq_zero.mp (abs_eq_zero.mp hp)

end Jacobson.WeightLimits



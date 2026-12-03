import Jacobson.EffectiveSupportWeakSampling

namespace Jacobson.EffectiveSupport.Sampling

open Filter MeasureTheory Set
open Jacobson.WeightLimits
open scoped Topology NNReal

private abbrev Law := {ν : FiniteMeasure Weight // ν.mass ≤ 1}

private instance : CompactSpace Law :=
  isCompact_iff_compactSpace.mp (isCompact_setOfPred_finiteMeasure_le_of_compactSpace Weight 1)

private noncomputable def momentProfile (ν : Law) (k : ℕ) : ℝ :=
  ∫ w : Weight, (w:ℝ)^k ∂(ν.val : Measure Weight)

private theorem continuous_momentProfile : Continuous momentProfile := by
  apply continuous_pi
  intro k
  let f : C(Weight,ℝ) := ⟨fun w => (w:ℝ)^k,continuous_subtype_val.pow k⟩
  exact (FiniteMeasure.continuous_integral_continuousMap f).comp continuous_subtype_val

private theorem momentProfile_injective : Function.Injective momentProfile := by
  intro ν κ h
  apply Subtype.ext
  have hm (x : Law) : (x.val.mass : ℝ) ≤ 1 := by exact_mod_cast x.property
  have ht : Tendsto (fun _ : ℕ => ν.val) atTop (𝓝 κ.val) := by
    apply weak_convergence_of_power_moments (fun _ => hm ν) (hm κ)
    intro k
    change Tendsto (fun _ : ℕ => momentProfile ν k) atTop (𝓝 (momentProfile κ k))
    rw [h]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds ht

private instance : FirstCountableTopology Law :=
  (continuous_momentProfile.isClosedEmbedding momentProfile_injective).isEmbedding.firstCountableTopology

/-- The two compact weight laws converge along the same ordinary
subsequence. Countably many moments separate bounded-mass laws. -/
theorem exists_joint_weak_subsequence (ν : ℕ → Bool → FiniteMeasure Weight)
    (hmass : ∀ n c, (ν n c).mass ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ limit : Bool → FiniteMeasure Weight,
      ∀ c, (limit c).mass ≤ 1 ∧ Tendsto (fun n => ν (φ n) c) atTop (𝓝 (limit c)) := by
  let seq (n : ℕ) : Law × Law := (⟨ν n false,hmass n false⟩,⟨ν n true,hmass n true⟩)
  obtain ⟨a,_,φ,hφ,h⟩ := (isCompact_univ (X := Law × Law)).tendsto_subseq
    (fun n => mem_univ (seq n))
  refine ⟨φ,hφ,fun c => if c then a.2.val else a.1.val,fun c => ?_⟩
  cases c
  · exact ⟨a.1.property,continuous_subtype_val.continuousAt.tendsto.comp h.fst_nhds⟩
  · exact ⟨a.2.property,continuous_subtype_val.continuousAt.tendsto.comp h.snd_nhds⟩

/-- The ordinary subsequence can realize the limits chosen by a
fixed ultrafilter. This preserves variance and flag limits from
the same sequence. -/
theorem exists_joint_weak_subsequence_along (U : Ultrafilter ℕ) (hU : (↑U : Filter ℕ) ≤ atTop)
    (ν : ℕ → Bool → FiniteMeasure Weight) (hmass : ∀ n c, (ν n c).mass ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ limit : Bool → FiniteMeasure Weight,
      ∀ c, (limit c).mass ≤ 1 ∧ Tendsto (fun n => ν (φ n) c) atTop (𝓝 (limit c)) ∧
        Tendsto (fun n => ν n c) ↑U (𝓝 (limit c)) := by
  let seq (n : ℕ) : Law × Law := (⟨ν n false,hmass n false⟩,⟨ν n true,hmass n true⟩)
  let a := (U.map seq).lim
  have hu : Tendsto seq ↑U (𝓝 a) := (U.map seq).le_nhds_lim
  have ha : MapClusterPt a atTop seq := by
    change NeBot (𝓝 a ⊓ Filter.map seq atTop)
    exact Filter.neBot_of_le (le_inf hu (Filter.map_mono hU))
  obtain ⟨φ,hφ,h⟩ := ha.tendsto_subseq
  refine ⟨φ,hφ,fun c => if c then a.2.val else a.1.val,fun c => ?_⟩
  cases c
  · exact ⟨a.1.property,continuous_subtype_val.continuousAt.tendsto.comp h.fst_nhds,
      continuous_subtype_val.continuousAt.tendsto.comp hu.fst_nhds⟩
  · exact ⟨a.2.property,continuous_subtype_val.continuousAt.tendsto.comp h.snd_nhds,
      continuous_subtype_val.continuousAt.tendsto.comp hu.snd_nhds⟩

#print axioms exists_joint_weak_subsequence
#print axioms exists_joint_weak_subsequence_along

end Jacobson.EffectiveSupport.Sampling

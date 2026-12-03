import Jacobson.CertificateActualPolynomial

/-! Triangle-cover feasibility of the six-point weight sample in the
certificate's concrete numeric coordinates. -/
namespace Jacobson.Certificate.Sampling

open MeasureTheory Relabeling
variable {Ω : Type*} [MeasurableSpace Ω]

private def triangleCoordinate (i j k : SixVertex) : Fin 6 → Slot :=
  ![i.castAdd 15,j.castAdd 15,k.castAdd 15,
    edgeNoise (Flags.position i j),edgeNoise (Flags.position i k),edgeNoise (Flags.position j k)]

private theorem triangleCoordinate_injective :
    ∀ i j k : SixVertex, i < j → j < k → Function.Injective (triangleCoordinate i j k) := by
  decide

private theorem orderedEndpoints :
    ∀ i j : SixVertex, i < j →
     Flags.position i j < 15 ∧ firstVertex (Flags.position i j) = i.castAdd 15 ∧
       secondVertex (Flags.position i j) = j.castAdd 15 := by decide

/-- Every triangle in the one six-point draw obeys its actual color
constraint, almost surely. -/
theorem model_mask_feasible {K : DecoratedSampler Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℝ} (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight) :
    ∀ᵐ u ∂(Measure.pi fun _ : Slot => μ),
      Flags.MaskFeasible (hostMask K u) (fun e => K.weight (fullSeed u e)) := by
  have ht : ∀ᵐ u ∂(Measure.pi fun _ : Slot => μ), ∀ i j k : SixVertex, i<j → j<k →
      let a := Flags.position i j
      let b := Flags.position i k
      let c := Flags.position j k
      (hostMask K u).testBit a = (hostMask K u).testBit b →
      (hostMask K u).testBit a = (hostMask K u).testBit c →
      1 ≤ K.weight (fullSeed u a) + K.weight (fullSeed u b) + K.weight (fullSeed u c) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ?_
    by_cases hij : i<j
    · by_cases hjk : j<k
      · have hp := EffectiveSupport.Sampling.select_coordinates μ (triangleCoordinate i j k)
          (triangleCoordinate_injective i j k hij hjk)
        filter_upwards [hp.quasiMeasurePreserving.ae h.triangle] with u hu
        obtain ⟨la,ha,hb⟩ := orderedEndpoints i j hij
        obtain ⟨lb,hc,hd⟩ := orderedEndpoints i k (hij.trans hjk)
        obtain ⟨lc,he,hf⟩ := orderedEndpoints j k hjk
        dsimp only
        intro _ _ h₁ h₂
        rw [hostMask_testBit _ _ la,hostMask_testBit _ _ lb] at h₁
        rw [hostMask_testBit _ _ la,hostMask_testBit _ _ lc] at h₂
        simp only [fullSeed,ha,hb,hc,hd,he,hf] at h₁ h₂ ⊢
        exact hu h₁ h₂
      · exact Filter.Eventually.of_forall fun _ _ hh => (hjk hh).elim
    · exact Filter.Eventually.of_forall fun _ hh => (hij hh).elim
  filter_upwards [ht] with _ hu
  exact ⟨fun _ => K.bounded_weight _,hu⟩

end Jacobson.Certificate.Sampling

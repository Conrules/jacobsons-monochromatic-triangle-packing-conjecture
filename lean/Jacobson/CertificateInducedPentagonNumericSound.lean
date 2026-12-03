import Jacobson.CertificateInducedPentagonNumericData
import Jacobson.CertificateInducedPentagonData
import Jacobson.CertificateInducedPentagonFast

/-! The numerical-only checksum uses the same edge positions, integer
Gram entries and six-point host scores as the semantic calculation. -/
namespace Jacobson.Certificate.InducedPentagon

open Flags Sampling Relabeling RootNumerics
open scoped BigOperators

private def fivePairPosition (i j : Fin 5) : Nat :=
  Cost.pairIndex (Cost.pairs 5) i.val j.val

private theorem firstFive_preserves_edge :
    ∀ i j : Fin 5, i ≠ j →
      Numeric.firstFiveEdges[fivePairPosition i j]? = some (omissionEdge 5 i j) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem cycleWords_exact :
    ∀ word : Fin 1024, Numeric.cycleWords.testBit word.val =
      decide (EffectiveSupport.redRegularFive (fun i j => word.val.testBit (fivePairPosition i j))) := by
  decide +kernel

private theorem numeric_cycle (m : Nat) : Numeric.isCycle m = lightOmissionBit m 5 := by
  let code := RootNumerics.extract m Numeric.firstFiveEdges
  have code_lt : code < 1024 := by
    change Cost.extractMask m Numeric.firstFiveEdges < 1024
    rw [extractMask_eq_encodeBits]
    simpa only [List.length_map, show 2^(Numeric.firstFiveEdges.length) = 1024 by decide] using
      (encodeBits_lt (Numeric.firstFiveEdges.map m.testBit))
  have bits (i j : Fin 5) (hne : i ≠ j) :
      code.testBit (fivePairPosition i j) = m.testBit (omissionEdge 5 i j) :=
    extractMask_bit _ _ _ _ (firstFive_preserves_edge i j hne)
  change Numeric.cycleWords.testBit code = lightOmissionBit m 5
  rw [show Numeric.cycleWords.testBit code =
      decide (EffectiveSupport.redRegularFive (fun i j => code.testBit (fivePairPosition i j)))
      from cycleWords_exact ⟨code,code_lt⟩]
  apply Bool.eq_iff_iff.mpr
  simp only [lightOmissionBit,decide_eq_true_eq]
  unfold EffectiveSupport.redRegularFive
  have term (i j : Fin 5) :
      (if j=i then (0:ℕ) else if code.testBit (fivePairPosition i j) then 1 else 0) =
      (if j=i then 0 else if m.testBit (omissionEdge 5 i j) then 1 else 0) := by
    by_cases e : j=i
    · simp [e]
    · simp [e,bits i j (Ne.symm e)]
  simp only [term]

private def Block.toNumeric (b : Block) : Numeric.Block :=
  ⟨b.size.rootEdges,b.size.attachmentEdges false,b.size.attachmentEdges true,
    b.rootMask,b.dimension,b.flagIndices,⟨b.gram.width,b.gram.bias,b.gram.word⟩⟩

private def Certificate.toNumeric (C : Certificate) : Numeric.Certificate :=
  ⟨C.objectiveWeight,C.blocks.map Block.toNumeric,C.upper⟩

private theorem numeric_metadata : Numeric.certificate = certificate.toNumeric := by decide +kernel

private theorem numeric_score (C : Certificate) (m : Nat) :
    C.toNumeric.score m = C.scoreOnMask m := by
  simp only [Certificate.toNumeric, Numeric.Certificate.score, Certificate.scoreOnMask,
    numeric_cycle, List.map_map]
  rfl

theorem numeric_rowScore (m : Nat) : Numeric.certificate.rowScore m = certificate.rowScore m := by
  rw [numeric_metadata, Certificate.rowScore_eq_poseBlocks, Numeric.Certificate.rowScore]
  congr 1
  apply List.map_congr_left
  intro part _
  unfold Numeric.Certificate.poseBlockScore Certificate.poseBlockScore
  simp_rw [numeric_score]
  rfl

theorem translate_numeric_check (masks : List Nat) (h : Numeric.certificate.checkRows masks = true) :
    certificate.checkRows masks = true := by
  simpa only [Numeric.Certificate.checkRows,Certificate.checkRows,numeric_rowScore,
    show Numeric.certificate.upper = certificate.upper from rfl] using h

#print axioms translate_numeric_check

end Jacobson.Certificate.InducedPentagon

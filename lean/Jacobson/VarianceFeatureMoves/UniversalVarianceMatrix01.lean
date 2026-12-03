import Jacobson.CertificateGramEntrySymmetry
import Jacobson.CertificateGroupMatrixCodes
import Jacobson.VarianceFeatureMoves.Moves
import Jacobson.CertificateUniversalVarianceRootGroups
import Jacobson.CertificateUniversalVarianceCandidateMixedGramData
import Jacobson.VarianceFeatureMoves.UniversalVarianceDispatch01
import Jacobson.VarianceFeatureMoves.UniversalVarianceSurface01

namespace Jacobson.Certificate.UniversalVariance.FeatureGroup01

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open PackedGram
attribute [local irreducible] CandidateMixedGramData.entry PackedGram.rankArrayEntry NumericalData.group01 CandidateFastGram.Family001.entry

theorem matrix01 : symmetricEntries NumericalData.group01 CandidateMixedGramData.entry := by
  apply symmetricEntries_of_codes NumericalData.group01 CandidateMixedGramData.entry [(1,124),(15,20),(16,20),(17,20)] knownCodes
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, fun _ h => (List.not_mem_nil h).elim⟩
  · intro i hi j hj
    change CandidateMixedGramData.entry 1 i j = CandidateMixedGramData.entry 1 j i
    rw [knownEntry1]
    exact CandidateFastGram.Family001.packedSurfaceSymmetric ⟨i,hi⟩ ⟨j,hj⟩
  · intro i _ j _
    change CandidateMixedGramData.entry 15 i j = CandidateMixedGramData.entry 15 j i
    rw [knownEntry15]
  · intro i _ j _
    change CandidateMixedGramData.entry 16 i j = CandidateMixedGramData.entry 16 j i
    rw [knownEntry16]
    exact rankArrayEntry_symmetric CandidateGramData.rows16 i j
  · intro i _ j _
    change CandidateMixedGramData.entry 17 i j = CandidateMixedGramData.entry 17 j i
    rw [knownEntry17]
    exact rankArrayEntry_symmetric CandidateGramData.rows17 i j
#print axioms matrix01

end Jacobson.Certificate.UniversalVariance.FeatureGroup01

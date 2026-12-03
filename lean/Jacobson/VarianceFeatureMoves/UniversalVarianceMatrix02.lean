import Jacobson.CertificateGramEntrySymmetry
import Jacobson.CertificateGroupMatrixCodes
import Jacobson.VarianceFeatureMoves.Moves
import Jacobson.CertificateUniversalVarianceRootGroups
import Jacobson.CertificateUniversalVarianceCandidateMixedGramData
import Jacobson.VarianceFeatureMoves.UniversalVarianceDispatch02
import Jacobson.VarianceFeatureMoves.UniversalVarianceSurface02

namespace Jacobson.Certificate.UniversalVariance.FeatureGroup02

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open PackedGram
attribute [local irreducible] CandidateMixedGramData.entry PackedGram.rankArrayEntry NumericalData.group02 CandidateFastGram.Family002.entry

theorem matrix02 : symmetricEntries NumericalData.group02 CandidateMixedGramData.entry := by
  apply symmetricEntries_of_codes NumericalData.group02 CandidateMixedGramData.entry [(2,124),(18,20),(19,20),(20,20)] knownCodes
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, fun _ h => (List.not_mem_nil h).elim⟩
  · intro i hi j hj
    change CandidateMixedGramData.entry 2 i j = CandidateMixedGramData.entry 2 j i
    rw [knownEntry2]
    exact CandidateFastGram.Family002.packedSurfaceSymmetric ⟨i,hi⟩ ⟨j,hj⟩
  · intro i _ j _
    change CandidateMixedGramData.entry 18 i j = CandidateMixedGramData.entry 18 j i
    rw [knownEntry18]
  · intro i _ j _
    change CandidateMixedGramData.entry 19 i j = CandidateMixedGramData.entry 19 j i
    rw [knownEntry19]
  · intro i _ j _
    change CandidateMixedGramData.entry 20 i j = CandidateMixedGramData.entry 20 j i
    rw [knownEntry20]
#print axioms matrix02

end Jacobson.Certificate.UniversalVariance.FeatureGroup02

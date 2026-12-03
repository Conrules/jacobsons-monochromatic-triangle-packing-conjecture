import Jacobson.CertificateGroupMatrixCodes
import Jacobson.CertificateUniversalVarianceRootGroups
import Jacobson.CertificateUniversalVarianceCandidateMixedGramData

namespace Jacobson.Certificate.UniversalVariance.FeatureGroup01

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem knownCodes : NumericalData.group01.families.map (fun x => (x.2, x.1.dim)) = [(1,124),(15,20),(16,20),(17,20)] := rfl

theorem knownEntry1 : CandidateMixedGramData.entry 1 = CandidateFastGram.Family001.entry := rfl
theorem knownEntry15 : CandidateMixedGramData.entry 15 = (fun _ _ => 0) := rfl
theorem knownEntry16 : CandidateMixedGramData.entry 16 = PackedGram.rankArrayEntry CandidateGramData.rows16 := rfl
theorem knownEntry17 : CandidateMixedGramData.entry 17 = PackedGram.rankArrayEntry CandidateGramData.rows17 := rfl
#print axioms knownCodes

end Jacobson.Certificate.UniversalVariance.FeatureGroup01

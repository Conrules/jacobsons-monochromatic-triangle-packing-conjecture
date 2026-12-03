import Jacobson.CertificateGroupMatrixCodes
import Jacobson.CertificateUniversalVarianceRootGroups
import Jacobson.CertificateUniversalVarianceCandidateMixedGramData

namespace Jacobson.Certificate.UniversalVariance.FeatureGroup02

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem knownCodes : NumericalData.group02.families.map (fun x => (x.2, x.1.dim)) = [(2,124),(18,20),(19,20),(20,20)] := rfl

theorem knownEntry2 : CandidateMixedGramData.entry 2 = CandidateFastGram.Family002.entry := rfl
theorem knownEntry18 : CandidateMixedGramData.entry 18 = (fun _ _ => 0) := rfl
theorem knownEntry19 : CandidateMixedGramData.entry 19 = (fun _ _ => 0) := rfl
theorem knownEntry20 : CandidateMixedGramData.entry 20 = (fun _ _ => 0) := rfl
#print axioms knownCodes

end Jacobson.Certificate.UniversalVariance.FeatureGroup02

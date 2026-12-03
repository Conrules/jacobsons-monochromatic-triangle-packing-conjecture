import Jacobson.CertificateGroupMatrixCodes
import Jacobson.CertificateStationarityRootGroups
import Jacobson.CertificateStationarityCandidateMixedGramData
import Jacobson.CertificateGramEntrySymmetry
import Jacobson.CertificateGramSurfaceSymmetry
import Jacobson.CertificateStationarityCandidateFastGram.Family003.Arithmetic
import Jacobson.CertificateStationarityCandidateFastGram.Family004.Arithmetic

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup00

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem knownCodes : NumericalData.group00.families.map (fun x => (x.2, x.1.dim)) = [(0,10),(14,4)] := rfl

theorem knownEntry0 : CandidateMixedGramData.entry 0 = PackedGram.rankArrayEntry CandidateGramData.rows0 := rfl
theorem knownEntry14 : CandidateMixedGramData.entry 14 = (fun _ _ => 0) := rfl

end Jacobson.Certificate.Stationarity.FastFeatureGroup00

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup00

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open PackedGram
attribute [local irreducible] CandidateMixedGramData.entry PackedGram.rankArrayEntry NumericalData.group00

theorem matrix00 : symmetricEntries NumericalData.group00 CandidateMixedGramData.entry := by
  apply symmetricEntries_of_codes NumericalData.group00 CandidateMixedGramData.entry [(0,10),(14,4)] knownCodes
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, fun _ h => (List.not_mem_nil h).elim⟩
  · intro i _ j _
    change CandidateMixedGramData.entry 0 i j = CandidateMixedGramData.entry 0 j i
    rw [knownEntry0]
    exact rankArrayEntry_symmetric CandidateGramData.rows0 i j
  · intro i _ j _
    change CandidateMixedGramData.entry 14 i j = CandidateMixedGramData.entry 14 j i
    rw [knownEntry14]

end Jacobson.Certificate.Stationarity.FastFeatureGroup00

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup03

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem knownCodes : NumericalData.group03.families.map (fun x => (x.2, x.1.dim)) = [(3,176),(21,16),(22,16),(23,16),(24,16),(25,16),(26,16),(27,16)] := rfl

theorem knownEntry3 : CandidateMixedGramData.entry 3 = CandidateFastGram.Family003.entry := rfl
theorem knownEntry21 : CandidateMixedGramData.entry 21 = (fun _ _ => 0) := rfl
theorem knownEntry22 : CandidateMixedGramData.entry 22 = (fun _ _ => 0) := rfl
theorem knownEntry23 : CandidateMixedGramData.entry 23 = (fun _ _ => 0) := rfl
theorem knownEntry24 : CandidateMixedGramData.entry 24 = (fun _ _ => 0) := rfl
theorem knownEntry25 : CandidateMixedGramData.entry 25 = (fun _ _ => 0) := rfl
theorem knownEntry26 : CandidateMixedGramData.entry 26 = (fun _ _ => 0) := rfl
theorem knownEntry27 : CandidateMixedGramData.entry 27 = (fun _ _ => 0) := rfl

end Jacobson.Certificate.Stationarity.FastFeatureGroup03

namespace Jacobson.Certificate.Stationarity.CandidateFastGram.Family003
open PackedGram
set_option maxHeartbeats 1000000
theorem fastSurfaceSymmetric (i j : Fin 176) : entry i.val j.val = entry j.val i.val :=
  checked.symmetricEntry coefficients entry (by unfold coefficients base; rfl) entry_eq i j
end Jacobson.Certificate.Stationarity.CandidateFastGram.Family003

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup03

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open PackedGram
attribute [local irreducible] CandidateMixedGramData.entry PackedGram.rankArrayEntry NumericalData.group03 CandidateFastGram.Family003.entry

theorem matrix03 : symmetricEntries NumericalData.group03 CandidateMixedGramData.entry := by
  apply symmetricEntries_of_codes NumericalData.group03 CandidateMixedGramData.entry [(3,176),(21,16),(22,16),(23,16),(24,16),(25,16),(26,16),(27,16)] knownCodes
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => (List.not_mem_nil h).elim⟩
  · intro i hi j hj
    change CandidateMixedGramData.entry 3 i j = CandidateMixedGramData.entry 3 j i
    rw [knownEntry3]
    exact CandidateFastGram.Family003.fastSurfaceSymmetric ⟨i,hi⟩ ⟨j,hj⟩
  · intro i _ j _
    change CandidateMixedGramData.entry 21 i j = CandidateMixedGramData.entry 21 j i
    rw [knownEntry21]
  · intro i _ j _
    change CandidateMixedGramData.entry 22 i j = CandidateMixedGramData.entry 22 j i
    rw [knownEntry22]
  · intro i _ j _
    change CandidateMixedGramData.entry 23 i j = CandidateMixedGramData.entry 23 j i
    rw [knownEntry23]
  · intro i _ j _
    change CandidateMixedGramData.entry 24 i j = CandidateMixedGramData.entry 24 j i
    rw [knownEntry24]
  · intro i _ j _
    change CandidateMixedGramData.entry 25 i j = CandidateMixedGramData.entry 25 j i
    rw [knownEntry25]
  · intro i _ j _
    change CandidateMixedGramData.entry 26 i j = CandidateMixedGramData.entry 26 j i
    rw [knownEntry26]
  · intro i _ j _
    change CandidateMixedGramData.entry 27 i j = CandidateMixedGramData.entry 27 j i
    rw [knownEntry27]

end Jacobson.Certificate.Stationarity.FastFeatureGroup03

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup04

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem knownCodes : NumericalData.group04.families.map (fun x => (x.2, x.1.dim)) = [(4,176),(28,16),(29,16),(30,16),(31,16),(32,16),(33,16),(34,16),(35,16),(36,16),(37,16),(38,16),(39,16)] := rfl

theorem knownEntry4 : CandidateMixedGramData.entry 4 = CandidateFastGram.Family004.entry := rfl
theorem knownEntry28 : CandidateMixedGramData.entry 28 = PackedGram.rankArrayEntry CandidateGramData.rows28 := rfl
theorem knownEntry29 : CandidateMixedGramData.entry 29 = (fun _ _ => 0) := rfl
theorem knownEntry30 : CandidateMixedGramData.entry 30 = PackedGram.rankArrayEntry CandidateGramData.rows30 := rfl
theorem knownEntry31 : CandidateMixedGramData.entry 31 = (fun _ _ => 0) := rfl
theorem knownEntry32 : CandidateMixedGramData.entry 32 = PackedGram.rankArrayEntry CandidateGramData.rows32 := rfl
theorem knownEntry33 : CandidateMixedGramData.entry 33 = (fun _ _ => 0) := rfl
theorem knownEntry34 : CandidateMixedGramData.entry 34 = PackedGram.rankArrayEntry CandidateGramData.rows34 := rfl
theorem knownEntry35 : CandidateMixedGramData.entry 35 = (fun _ _ => 0) := rfl
theorem knownEntry36 : CandidateMixedGramData.entry 36 = (fun _ _ => 0) := rfl
theorem knownEntry37 : CandidateMixedGramData.entry 37 = (fun _ _ => 0) := rfl
theorem knownEntry38 : CandidateMixedGramData.entry 38 = (fun _ _ => 0) := rfl
theorem knownEntry39 : CandidateMixedGramData.entry 39 = PackedGram.rankArrayEntry CandidateGramData.rows39 := rfl

end Jacobson.Certificate.Stationarity.FastFeatureGroup04

namespace Jacobson.Certificate.Stationarity.CandidateFastGram.Family004
open PackedGram
set_option maxHeartbeats 1000000
theorem fastSurfaceSymmetric (i j : Fin 176) : entry i.val j.val = entry j.val i.val :=
  checked.symmetricEntry coefficients entry (by unfold coefficients base; rfl) entry_eq i j
end Jacobson.Certificate.Stationarity.CandidateFastGram.Family004

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup04

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open PackedGram
attribute [local irreducible] CandidateMixedGramData.entry PackedGram.rankArrayEntry NumericalData.group04 CandidateFastGram.Family004.entry

theorem matrix04 : symmetricEntries NumericalData.group04 CandidateMixedGramData.entry := by
  apply symmetricEntries_of_codes NumericalData.group04 CandidateMixedGramData.entry [(4,176),(28,16),(29,16),(30,16),(31,16),(32,16),(33,16),(34,16),(35,16),(36,16),(37,16),(38,16),(39,16)] knownCodes
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => (List.not_mem_nil h).elim⟩
  · intro i hi j hj
    change CandidateMixedGramData.entry 4 i j = CandidateMixedGramData.entry 4 j i
    rw [knownEntry4]
    exact CandidateFastGram.Family004.fastSurfaceSymmetric ⟨i,hi⟩ ⟨j,hj⟩
  · intro i _ j _
    change CandidateMixedGramData.entry 28 i j = CandidateMixedGramData.entry 28 j i
    rw [knownEntry28]
    exact rankArrayEntry_symmetric CandidateGramData.rows28 i j
  · intro i _ j _
    change CandidateMixedGramData.entry 29 i j = CandidateMixedGramData.entry 29 j i
    rw [knownEntry29]
  · intro i _ j _
    change CandidateMixedGramData.entry 30 i j = CandidateMixedGramData.entry 30 j i
    rw [knownEntry30]
    exact rankArrayEntry_symmetric CandidateGramData.rows30 i j
  · intro i _ j _
    change CandidateMixedGramData.entry 31 i j = CandidateMixedGramData.entry 31 j i
    rw [knownEntry31]
  · intro i _ j _
    change CandidateMixedGramData.entry 32 i j = CandidateMixedGramData.entry 32 j i
    rw [knownEntry32]
    exact rankArrayEntry_symmetric CandidateGramData.rows32 i j
  · intro i _ j _
    change CandidateMixedGramData.entry 33 i j = CandidateMixedGramData.entry 33 j i
    rw [knownEntry33]
  · intro i _ j _
    change CandidateMixedGramData.entry 34 i j = CandidateMixedGramData.entry 34 j i
    rw [knownEntry34]
    exact rankArrayEntry_symmetric CandidateGramData.rows34 i j
  · intro i _ j _
    change CandidateMixedGramData.entry 35 i j = CandidateMixedGramData.entry 35 j i
    rw [knownEntry35]
  · intro i _ j _
    change CandidateMixedGramData.entry 36 i j = CandidateMixedGramData.entry 36 j i
    rw [knownEntry36]
  · intro i _ j _
    change CandidateMixedGramData.entry 37 i j = CandidateMixedGramData.entry 37 j i
    rw [knownEntry37]
  · intro i _ j _
    change CandidateMixedGramData.entry 38 i j = CandidateMixedGramData.entry 38 j i
    rw [knownEntry38]
  · intro i _ j _
    change CandidateMixedGramData.entry 39 i j = CandidateMixedGramData.entry 39 j i
    rw [knownEntry39]
    exact rankArrayEntry_symmetric CandidateGramData.rows39 i j

end Jacobson.Certificate.Stationarity.FastFeatureGroup04

#check Jacobson.Certificate.Stationarity.FastFeatureGroup04.matrix04

import Jacobson.CertificateGroupMatrixCodes
import Jacobson.CertificateStationarityRootGroups
import Jacobson.CertificateStationarityCandidateMixedGramData
import Jacobson.CertificateGramSurfaceSymmetry
import Jacobson.CertificateStationarityCandidateFastGram.Family005.Arithmetic
import Jacobson.CertificateGramEntrySymmetry
import Jacobson.CertificateStationarityCandidateFastGram.Family006.Arithmetic
import Jacobson.CertificateStationarityCandidateFastGram.Family007.Arithmetic

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup05

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem knownCodes : NumericalData.group05.families.map (fun x => (x.2, x.1.dim)) = [(5,176),(40,16),(41,16),(42,16),(43,16),(44,16),(45,16),(46,16),(47,16),(48,16),(49,16),(50,16),(51,16)] := rfl

theorem knownEntry5 : CandidateMixedGramData.entry 5 = CandidateFastGram.Family005.entry := rfl
theorem knownEntry40 : CandidateMixedGramData.entry 40 = (fun _ _ => 0) := rfl
theorem knownEntry41 : CandidateMixedGramData.entry 41 = (fun _ _ => 0) := rfl
theorem knownEntry42 : CandidateMixedGramData.entry 42 = PackedGram.rankArrayEntry CandidateGramData.rows42 := rfl
theorem knownEntry43 : CandidateMixedGramData.entry 43 = (fun _ _ => 0) := rfl
theorem knownEntry44 : CandidateMixedGramData.entry 44 = (fun _ _ => 0) := rfl
theorem knownEntry45 : CandidateMixedGramData.entry 45 = (fun _ _ => 0) := rfl
theorem knownEntry46 : CandidateMixedGramData.entry 46 = (fun _ _ => 0) := rfl
theorem knownEntry47 : CandidateMixedGramData.entry 47 = (fun _ _ => 0) := rfl
theorem knownEntry48 : CandidateMixedGramData.entry 48 = (fun _ _ => 0) := rfl
theorem knownEntry49 : CandidateMixedGramData.entry 49 = (fun _ _ => 0) := rfl
theorem knownEntry50 : CandidateMixedGramData.entry 50 = PackedGram.rankArrayEntry CandidateGramData.rows50 := rfl
theorem knownEntry51 : CandidateMixedGramData.entry 51 = (fun _ _ => 0) := rfl

end Jacobson.Certificate.Stationarity.FastFeatureGroup05

namespace Jacobson.Certificate.Stationarity.CandidateFastGram.Family005
open PackedGram
set_option maxHeartbeats 1000000
theorem fastSurfaceSymmetric (i j : Fin 176) : entry i.val j.val = entry j.val i.val :=
  checked.symmetricEntry coefficients entry (by unfold coefficients base; rfl) entry_eq i j
end Jacobson.Certificate.Stationarity.CandidateFastGram.Family005

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup05

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open PackedGram
attribute [local irreducible] CandidateMixedGramData.entry PackedGram.rankArrayEntry NumericalData.group05 CandidateFastGram.Family005.entry

theorem matrix05 : symmetricEntries NumericalData.group05 CandidateMixedGramData.entry := by
  apply symmetricEntries_of_codes NumericalData.group05 CandidateMixedGramData.entry [(5,176),(40,16),(41,16),(42,16),(43,16),(44,16),(45,16),(46,16),(47,16),(48,16),(49,16),(50,16),(51,16)] knownCodes
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => (List.not_mem_nil h).elim⟩
  · intro i hi j hj
    change CandidateMixedGramData.entry 5 i j = CandidateMixedGramData.entry 5 j i
    rw [knownEntry5]
    exact CandidateFastGram.Family005.fastSurfaceSymmetric ⟨i,hi⟩ ⟨j,hj⟩
  · intro i _ j _
    change CandidateMixedGramData.entry 40 i j = CandidateMixedGramData.entry 40 j i
    rw [knownEntry40]
  · intro i _ j _
    change CandidateMixedGramData.entry 41 i j = CandidateMixedGramData.entry 41 j i
    rw [knownEntry41]
  · intro i _ j _
    change CandidateMixedGramData.entry 42 i j = CandidateMixedGramData.entry 42 j i
    rw [knownEntry42]
    exact rankArrayEntry_symmetric CandidateGramData.rows42 i j
  · intro i _ j _
    change CandidateMixedGramData.entry 43 i j = CandidateMixedGramData.entry 43 j i
    rw [knownEntry43]
  · intro i _ j _
    change CandidateMixedGramData.entry 44 i j = CandidateMixedGramData.entry 44 j i
    rw [knownEntry44]
  · intro i _ j _
    change CandidateMixedGramData.entry 45 i j = CandidateMixedGramData.entry 45 j i
    rw [knownEntry45]
  · intro i _ j _
    change CandidateMixedGramData.entry 46 i j = CandidateMixedGramData.entry 46 j i
    rw [knownEntry46]
  · intro i _ j _
    change CandidateMixedGramData.entry 47 i j = CandidateMixedGramData.entry 47 j i
    rw [knownEntry47]
  · intro i _ j _
    change CandidateMixedGramData.entry 48 i j = CandidateMixedGramData.entry 48 j i
    rw [knownEntry48]
  · intro i _ j _
    change CandidateMixedGramData.entry 49 i j = CandidateMixedGramData.entry 49 j i
    rw [knownEntry49]
  · intro i _ j _
    change CandidateMixedGramData.entry 50 i j = CandidateMixedGramData.entry 50 j i
    rw [knownEntry50]
    exact rankArrayEntry_symmetric CandidateGramData.rows50 i j
  · intro i _ j _
    change CandidateMixedGramData.entry 51 i j = CandidateMixedGramData.entry 51 j i
    rw [knownEntry51]

end Jacobson.Certificate.Stationarity.FastFeatureGroup05

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup06

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem knownCodes : NumericalData.group06.families.map (fun x => (x.2, x.1.dim)) = [(6,176),(52,16),(53,16),(54,16),(55,16),(56,16),(57,16),(58,16),(59,16)] := rfl

theorem knownEntry6 : CandidateMixedGramData.entry 6 = CandidateFastGram.Family006.entry := rfl
theorem knownEntry52 : CandidateMixedGramData.entry 52 = (fun _ _ => 0) := rfl
theorem knownEntry53 : CandidateMixedGramData.entry 53 = (fun _ _ => 0) := rfl
theorem knownEntry54 : CandidateMixedGramData.entry 54 = (fun _ _ => 0) := rfl
theorem knownEntry55 : CandidateMixedGramData.entry 55 = (fun _ _ => 0) := rfl
theorem knownEntry56 : CandidateMixedGramData.entry 56 = PackedGram.rankArrayEntry CandidateGramData.rows56 := rfl
theorem knownEntry57 : CandidateMixedGramData.entry 57 = (fun _ _ => 0) := rfl
theorem knownEntry58 : CandidateMixedGramData.entry 58 = (fun _ _ => 0) := rfl
theorem knownEntry59 : CandidateMixedGramData.entry 59 = (fun _ _ => 0) := rfl

end Jacobson.Certificate.Stationarity.FastFeatureGroup06

namespace Jacobson.Certificate.Stationarity.CandidateFastGram.Family006
open PackedGram
set_option maxHeartbeats 1000000
theorem fastSurfaceSymmetric (i j : Fin 176) : entry i.val j.val = entry j.val i.val :=
  checked.symmetricEntry coefficients entry (by unfold coefficients base; rfl) entry_eq i j
end Jacobson.Certificate.Stationarity.CandidateFastGram.Family006

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup06

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open PackedGram
attribute [local irreducible] CandidateMixedGramData.entry PackedGram.rankArrayEntry NumericalData.group06 CandidateFastGram.Family006.entry

theorem matrix06 : symmetricEntries NumericalData.group06 CandidateMixedGramData.entry := by
  apply symmetricEntries_of_codes NumericalData.group06 CandidateMixedGramData.entry [(6,176),(52,16),(53,16),(54,16),(55,16),(56,16),(57,16),(58,16),(59,16)] knownCodes
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => (List.not_mem_nil h).elim⟩
  · intro i hi j hj
    change CandidateMixedGramData.entry 6 i j = CandidateMixedGramData.entry 6 j i
    rw [knownEntry6]
    exact CandidateFastGram.Family006.fastSurfaceSymmetric ⟨i,hi⟩ ⟨j,hj⟩
  · intro i _ j _
    change CandidateMixedGramData.entry 52 i j = CandidateMixedGramData.entry 52 j i
    rw [knownEntry52]
  · intro i _ j _
    change CandidateMixedGramData.entry 53 i j = CandidateMixedGramData.entry 53 j i
    rw [knownEntry53]
  · intro i _ j _
    change CandidateMixedGramData.entry 54 i j = CandidateMixedGramData.entry 54 j i
    rw [knownEntry54]
  · intro i _ j _
    change CandidateMixedGramData.entry 55 i j = CandidateMixedGramData.entry 55 j i
    rw [knownEntry55]
  · intro i _ j _
    change CandidateMixedGramData.entry 56 i j = CandidateMixedGramData.entry 56 j i
    rw [knownEntry56]
    exact rankArrayEntry_symmetric CandidateGramData.rows56 i j
  · intro i _ j _
    change CandidateMixedGramData.entry 57 i j = CandidateMixedGramData.entry 57 j i
    rw [knownEntry57]
  · intro i _ j _
    change CandidateMixedGramData.entry 58 i j = CandidateMixedGramData.entry 58 j i
    rw [knownEntry58]
  · intro i _ j _
    change CandidateMixedGramData.entry 59 i j = CandidateMixedGramData.entry 59 j i
    rw [knownEntry59]

end Jacobson.Certificate.Stationarity.FastFeatureGroup06

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup07

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem knownCodes : NumericalData.group07.families.map (fun x => (x.2, x.1.dim)) = [(7,176),(60,16),(61,16),(62,16),(63,16),(64,16),(65,16),(66,16)] := rfl

theorem knownEntry7 : CandidateMixedGramData.entry 7 = CandidateFastGram.Family007.entry := rfl
theorem knownEntry60 : CandidateMixedGramData.entry 60 = (fun _ _ => 0) := rfl
theorem knownEntry61 : CandidateMixedGramData.entry 61 = PackedGram.rankArrayEntry CandidateGramData.rows61 := rfl
theorem knownEntry62 : CandidateMixedGramData.entry 62 = (fun _ _ => 0) := rfl
theorem knownEntry63 : CandidateMixedGramData.entry 63 = (fun _ _ => 0) := rfl
theorem knownEntry64 : CandidateMixedGramData.entry 64 = (fun _ _ => 0) := rfl
theorem knownEntry65 : CandidateMixedGramData.entry 65 = (fun _ _ => 0) := rfl
theorem knownEntry66 : CandidateMixedGramData.entry 66 = (fun _ _ => 0) := rfl

end Jacobson.Certificate.Stationarity.FastFeatureGroup07

namespace Jacobson.Certificate.Stationarity.CandidateFastGram.Family007
open PackedGram
set_option maxHeartbeats 1000000
theorem fastSurfaceSymmetric (i j : Fin 176) : entry i.val j.val = entry j.val i.val :=
  checked.symmetricEntry coefficients entry (by unfold coefficients base; rfl) entry_eq i j
end Jacobson.Certificate.Stationarity.CandidateFastGram.Family007

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup07

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open PackedGram
attribute [local irreducible] CandidateMixedGramData.entry PackedGram.rankArrayEntry NumericalData.group07 CandidateFastGram.Family007.entry

theorem matrix07 : symmetricEntries NumericalData.group07 CandidateMixedGramData.entry := by
  apply symmetricEntries_of_codes NumericalData.group07 CandidateMixedGramData.entry [(7,176),(60,16),(61,16),(62,16),(63,16),(64,16),(65,16),(66,16)] knownCodes
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => (List.not_mem_nil h).elim⟩
  · intro i hi j hj
    change CandidateMixedGramData.entry 7 i j = CandidateMixedGramData.entry 7 j i
    rw [knownEntry7]
    exact CandidateFastGram.Family007.fastSurfaceSymmetric ⟨i,hi⟩ ⟨j,hj⟩
  · intro i _ j _
    change CandidateMixedGramData.entry 60 i j = CandidateMixedGramData.entry 60 j i
    rw [knownEntry60]
  · intro i _ j _
    change CandidateMixedGramData.entry 61 i j = CandidateMixedGramData.entry 61 j i
    rw [knownEntry61]
    exact rankArrayEntry_symmetric CandidateGramData.rows61 i j
  · intro i _ j _
    change CandidateMixedGramData.entry 62 i j = CandidateMixedGramData.entry 62 j i
    rw [knownEntry62]
  · intro i _ j _
    change CandidateMixedGramData.entry 63 i j = CandidateMixedGramData.entry 63 j i
    rw [knownEntry63]
  · intro i _ j _
    change CandidateMixedGramData.entry 64 i j = CandidateMixedGramData.entry 64 j i
    rw [knownEntry64]
  · intro i _ j _
    change CandidateMixedGramData.entry 65 i j = CandidateMixedGramData.entry 65 j i
    rw [knownEntry65]
  · intro i _ j _
    change CandidateMixedGramData.entry 66 i j = CandidateMixedGramData.entry 66 j i
    rw [knownEntry66]

end Jacobson.Certificate.Stationarity.FastFeatureGroup07

#check Jacobson.Certificate.Stationarity.FastFeatureGroup07.matrix07

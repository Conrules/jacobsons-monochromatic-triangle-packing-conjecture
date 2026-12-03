import Jacobson.CertificateGroupMatrixCodes
import Jacobson.CertificateStationarityRootGroups
import Jacobson.CertificateStationarityCandidateMixedGramData
import Jacobson.CertificateGramSurfaceSymmetry
import Jacobson.CertificateStationarityCandidateFastGram.Family008.Arithmetic
import Jacobson.CertificateGramEntrySymmetry
import Jacobson.CertificateStationarityCandidateFastGram.Family009.Arithmetic
import Jacobson.CertificateStationarityCandidateFastGram.Family010.Arithmetic

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup08

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem knownCodes : NumericalData.group08.families.map (fun x => (x.2, x.1.dim)) = [(8,176),(67,16),(68,16),(69,16),(70,16),(71,16)] := rfl

theorem knownEntry8 : CandidateMixedGramData.entry 8 = CandidateFastGram.Family008.entry := rfl
theorem knownEntry67 : CandidateMixedGramData.entry 67 = (fun _ _ => 0) := rfl
theorem knownEntry68 : CandidateMixedGramData.entry 68 = (fun _ _ => 0) := rfl
theorem knownEntry69 : CandidateMixedGramData.entry 69 = (fun _ _ => 0) := rfl
theorem knownEntry70 : CandidateMixedGramData.entry 70 = PackedGram.rankArrayEntry CandidateGramData.rows70 := rfl
theorem knownEntry71 : CandidateMixedGramData.entry 71 = PackedGram.rankArrayEntry CandidateGramData.rows71 := rfl

end Jacobson.Certificate.Stationarity.FastFeatureGroup08

namespace Jacobson.Certificate.Stationarity.CandidateFastGram.Family008
open PackedGram
set_option maxHeartbeats 1000000
theorem fastSurfaceSymmetric (i j : Fin 176) : entry i.val j.val = entry j.val i.val :=
  checked.symmetricEntry coefficients entry (by unfold coefficients base; rfl) entry_eq i j
end Jacobson.Certificate.Stationarity.CandidateFastGram.Family008

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup08

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open PackedGram
attribute [local irreducible] CandidateMixedGramData.entry PackedGram.rankArrayEntry NumericalData.group08 CandidateFastGram.Family008.entry

theorem matrix08 : symmetricEntries NumericalData.group08 CandidateMixedGramData.entry := by
  apply symmetricEntries_of_codes NumericalData.group08 CandidateMixedGramData.entry [(8,176),(67,16),(68,16),(69,16),(70,16),(71,16)] knownCodes
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ h => (List.not_mem_nil h).elim⟩
  · intro i hi j hj
    change CandidateMixedGramData.entry 8 i j = CandidateMixedGramData.entry 8 j i
    rw [knownEntry8]
    exact CandidateFastGram.Family008.fastSurfaceSymmetric ⟨i,hi⟩ ⟨j,hj⟩
  · intro i _ j _
    change CandidateMixedGramData.entry 67 i j = CandidateMixedGramData.entry 67 j i
    rw [knownEntry67]
  · intro i _ j _
    change CandidateMixedGramData.entry 68 i j = CandidateMixedGramData.entry 68 j i
    rw [knownEntry68]
  · intro i _ j _
    change CandidateMixedGramData.entry 69 i j = CandidateMixedGramData.entry 69 j i
    rw [knownEntry69]
  · intro i _ j _
    change CandidateMixedGramData.entry 70 i j = CandidateMixedGramData.entry 70 j i
    rw [knownEntry70]
    exact rankArrayEntry_symmetric CandidateGramData.rows70 i j
  · intro i _ j _
    change CandidateMixedGramData.entry 71 i j = CandidateMixedGramData.entry 71 j i
    rw [knownEntry71]
    exact rankArrayEntry_symmetric CandidateGramData.rows71 i j

end Jacobson.Certificate.Stationarity.FastFeatureGroup08

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup09

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem knownCodes : NumericalData.group09.families.map (fun x => (x.2, x.1.dim)) = [(9,176),(72,16),(73,16),(74,16),(75,16),(76,16),(77,16),(78,16),(79,16),(80,16),(81,16),(82,16),(83,16),(84,16)] := rfl

theorem knownEntry9 : CandidateMixedGramData.entry 9 = CandidateFastGram.Family009.entry := rfl
theorem knownEntry72 : CandidateMixedGramData.entry 72 = (fun _ _ => 0) := rfl
theorem knownEntry73 : CandidateMixedGramData.entry 73 = (fun _ _ => 0) := rfl
theorem knownEntry74 : CandidateMixedGramData.entry 74 = PackedGram.rankArrayEntry CandidateGramData.rows74 := rfl
theorem knownEntry75 : CandidateMixedGramData.entry 75 = PackedGram.rankArrayEntry CandidateGramData.rows75 := rfl
theorem knownEntry76 : CandidateMixedGramData.entry 76 = (fun _ _ => 0) := rfl
theorem knownEntry77 : CandidateMixedGramData.entry 77 = (fun _ _ => 0) := rfl
theorem knownEntry78 : CandidateMixedGramData.entry 78 = (fun _ _ => 0) := rfl
theorem knownEntry79 : CandidateMixedGramData.entry 79 = PackedGram.rankArrayEntry CandidateGramData.rows79 := rfl
theorem knownEntry80 : CandidateMixedGramData.entry 80 = PackedGram.rankArrayEntry CandidateGramData.rows80 := rfl
theorem knownEntry81 : CandidateMixedGramData.entry 81 = (fun _ _ => 0) := rfl
theorem knownEntry82 : CandidateMixedGramData.entry 82 = (fun _ _ => 0) := rfl
theorem knownEntry83 : CandidateMixedGramData.entry 83 = (fun _ _ => 0) := rfl
theorem knownEntry84 : CandidateMixedGramData.entry 84 = (fun _ _ => 0) := rfl

end Jacobson.Certificate.Stationarity.FastFeatureGroup09

namespace Jacobson.Certificate.Stationarity.CandidateFastGram.Family009
open PackedGram
set_option maxHeartbeats 1000000
theorem fastSurfaceSymmetric (i j : Fin 176) : entry i.val j.val = entry j.val i.val :=
  checked.symmetricEntry coefficients entry (by unfold coefficients base; rfl) entry_eq i j
end Jacobson.Certificate.Stationarity.CandidateFastGram.Family009

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup09

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open PackedGram
attribute [local irreducible] CandidateMixedGramData.entry PackedGram.rankArrayEntry NumericalData.group09 CandidateFastGram.Family009.entry

theorem matrix09 : symmetricEntries NumericalData.group09 CandidateMixedGramData.entry := by
  apply symmetricEntries_of_codes NumericalData.group09 CandidateMixedGramData.entry [(9,176),(72,16),(73,16),(74,16),(75,16),(76,16),(77,16),(78,16),(79,16),(80,16),(81,16),(82,16),(83,16),(84,16)] knownCodes
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => (List.not_mem_nil h).elim⟩
  · intro i hi j hj
    change CandidateMixedGramData.entry 9 i j = CandidateMixedGramData.entry 9 j i
    rw [knownEntry9]
    exact CandidateFastGram.Family009.fastSurfaceSymmetric ⟨i,hi⟩ ⟨j,hj⟩
  · intro i _ j _
    change CandidateMixedGramData.entry 72 i j = CandidateMixedGramData.entry 72 j i
    rw [knownEntry72]
  · intro i _ j _
    change CandidateMixedGramData.entry 73 i j = CandidateMixedGramData.entry 73 j i
    rw [knownEntry73]
  · intro i _ j _
    change CandidateMixedGramData.entry 74 i j = CandidateMixedGramData.entry 74 j i
    rw [knownEntry74]
    exact rankArrayEntry_symmetric CandidateGramData.rows74 i j
  · intro i _ j _
    change CandidateMixedGramData.entry 75 i j = CandidateMixedGramData.entry 75 j i
    rw [knownEntry75]
    exact rankArrayEntry_symmetric CandidateGramData.rows75 i j
  · intro i _ j _
    change CandidateMixedGramData.entry 76 i j = CandidateMixedGramData.entry 76 j i
    rw [knownEntry76]
  · intro i _ j _
    change CandidateMixedGramData.entry 77 i j = CandidateMixedGramData.entry 77 j i
    rw [knownEntry77]
  · intro i _ j _
    change CandidateMixedGramData.entry 78 i j = CandidateMixedGramData.entry 78 j i
    rw [knownEntry78]
  · intro i _ j _
    change CandidateMixedGramData.entry 79 i j = CandidateMixedGramData.entry 79 j i
    rw [knownEntry79]
    exact rankArrayEntry_symmetric CandidateGramData.rows79 i j
  · intro i _ j _
    change CandidateMixedGramData.entry 80 i j = CandidateMixedGramData.entry 80 j i
    rw [knownEntry80]
    exact rankArrayEntry_symmetric CandidateGramData.rows80 i j
  · intro i _ j _
    change CandidateMixedGramData.entry 81 i j = CandidateMixedGramData.entry 81 j i
    rw [knownEntry81]
  · intro i _ j _
    change CandidateMixedGramData.entry 82 i j = CandidateMixedGramData.entry 82 j i
    rw [knownEntry82]
  · intro i _ j _
    change CandidateMixedGramData.entry 83 i j = CandidateMixedGramData.entry 83 j i
    rw [knownEntry83]
  · intro i _ j _
    change CandidateMixedGramData.entry 84 i j = CandidateMixedGramData.entry 84 j i
    rw [knownEntry84]

end Jacobson.Certificate.Stationarity.FastFeatureGroup09

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup10

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem knownCodes : NumericalData.group10.families.map (fun x => (x.2, x.1.dim)) = [(10,176),(85,16),(86,16),(87,16),(88,16),(89,16),(90,16),(91,16),(92,16)] := rfl

theorem knownEntry10 : CandidateMixedGramData.entry 10 = CandidateFastGram.Family010.entry := rfl
theorem knownEntry85 : CandidateMixedGramData.entry 85 = (fun _ _ => 0) := rfl
theorem knownEntry86 : CandidateMixedGramData.entry 86 = (fun _ _ => 0) := rfl
theorem knownEntry87 : CandidateMixedGramData.entry 87 = (fun _ _ => 0) := rfl
theorem knownEntry88 : CandidateMixedGramData.entry 88 = (fun _ _ => 0) := rfl
theorem knownEntry89 : CandidateMixedGramData.entry 89 = (fun _ _ => 0) := rfl
theorem knownEntry90 : CandidateMixedGramData.entry 90 = PackedGram.rankArrayEntry CandidateGramData.rows90 := rfl
theorem knownEntry91 : CandidateMixedGramData.entry 91 = (fun _ _ => 0) := rfl
theorem knownEntry92 : CandidateMixedGramData.entry 92 = (fun _ _ => 0) := rfl

end Jacobson.Certificate.Stationarity.FastFeatureGroup10

namespace Jacobson.Certificate.Stationarity.CandidateFastGram.Family010
open PackedGram
set_option maxHeartbeats 1000000
theorem fastSurfaceSymmetric (i j : Fin 176) : entry i.val j.val = entry j.val i.val :=
  checked.symmetricEntry coefficients entry (by unfold coefficients base; rfl) entry_eq i j
end Jacobson.Certificate.Stationarity.CandidateFastGram.Family010

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup10

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open PackedGram
attribute [local irreducible] CandidateMixedGramData.entry PackedGram.rankArrayEntry NumericalData.group10 CandidateFastGram.Family010.entry

theorem matrix10 : symmetricEntries NumericalData.group10 CandidateMixedGramData.entry := by
  apply symmetricEntries_of_codes NumericalData.group10 CandidateMixedGramData.entry [(10,176),(85,16),(86,16),(87,16),(88,16),(89,16),(90,16),(91,16),(92,16)] knownCodes
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => (List.not_mem_nil h).elim⟩
  · intro i hi j hj
    change CandidateMixedGramData.entry 10 i j = CandidateMixedGramData.entry 10 j i
    rw [knownEntry10]
    exact CandidateFastGram.Family010.fastSurfaceSymmetric ⟨i,hi⟩ ⟨j,hj⟩
  · intro i _ j _
    change CandidateMixedGramData.entry 85 i j = CandidateMixedGramData.entry 85 j i
    rw [knownEntry85]
  · intro i _ j _
    change CandidateMixedGramData.entry 86 i j = CandidateMixedGramData.entry 86 j i
    rw [knownEntry86]
  · intro i _ j _
    change CandidateMixedGramData.entry 87 i j = CandidateMixedGramData.entry 87 j i
    rw [knownEntry87]
  · intro i _ j _
    change CandidateMixedGramData.entry 88 i j = CandidateMixedGramData.entry 88 j i
    rw [knownEntry88]
  · intro i _ j _
    change CandidateMixedGramData.entry 89 i j = CandidateMixedGramData.entry 89 j i
    rw [knownEntry89]
  · intro i _ j _
    change CandidateMixedGramData.entry 90 i j = CandidateMixedGramData.entry 90 j i
    rw [knownEntry90]
    exact rankArrayEntry_symmetric CandidateGramData.rows90 i j
  · intro i _ j _
    change CandidateMixedGramData.entry 91 i j = CandidateMixedGramData.entry 91 j i
    rw [knownEntry91]
  · intro i _ j _
    change CandidateMixedGramData.entry 92 i j = CandidateMixedGramData.entry 92 j i
    rw [knownEntry92]

end Jacobson.Certificate.Stationarity.FastFeatureGroup10

#check Jacobson.Certificate.Stationarity.FastFeatureGroup10.matrix10

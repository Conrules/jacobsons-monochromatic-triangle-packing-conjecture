import Jacobson.CertificateGroupMatrixCodes
import Jacobson.CertificateStationarityRootGroups
import Jacobson.CertificateStationarityCandidateMixedGramData
import Jacobson.CertificateGramSurfaceSymmetry
import Jacobson.CertificateStationarityCandidateFastGram.Family011.Arithmetic
import Jacobson.CertificateGramEntrySymmetry
import Jacobson.CertificateStationarityCandidateFastGram.Family012.Arithmetic
import Jacobson.CertificateStationarityCandidateFastGram.Family013.Arithmetic

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup11

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem knownCodes : NumericalData.group11.families.map (fun x => (x.2, x.1.dim)) = [(11,176),(93,16),(94,16),(95,16),(96,16),(97,16),(98,16),(99,16)] := rfl

theorem knownEntry11 : CandidateMixedGramData.entry 11 = CandidateFastGram.Family011.entry := rfl
theorem knownEntry93 : CandidateMixedGramData.entry 93 = (fun _ _ => 0) := rfl
theorem knownEntry94 : CandidateMixedGramData.entry 94 = (fun _ _ => 0) := rfl
theorem knownEntry95 : CandidateMixedGramData.entry 95 = (fun _ _ => 0) := rfl
theorem knownEntry96 : CandidateMixedGramData.entry 96 = (fun _ _ => 0) := rfl
theorem knownEntry97 : CandidateMixedGramData.entry 97 = (fun _ _ => 0) := rfl
theorem knownEntry98 : CandidateMixedGramData.entry 98 = (fun _ _ => 0) := rfl
theorem knownEntry99 : CandidateMixedGramData.entry 99 = (fun _ _ => 0) := rfl

end Jacobson.Certificate.Stationarity.FastFeatureGroup11

namespace Jacobson.Certificate.Stationarity.CandidateFastGram.Family011
open PackedGram
set_option maxHeartbeats 1000000
theorem fastSurfaceSymmetric (i j : Fin 176) : entry i.val j.val = entry j.val i.val :=
  checked.symmetricEntry coefficients entry (by unfold coefficients base; rfl) entry_eq i j
end Jacobson.Certificate.Stationarity.CandidateFastGram.Family011

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup11

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open PackedGram
attribute [local irreducible] CandidateMixedGramData.entry PackedGram.rankArrayEntry NumericalData.group11 CandidateFastGram.Family011.entry

theorem matrix11 : symmetricEntries NumericalData.group11 CandidateMixedGramData.entry := by
  apply symmetricEntries_of_codes NumericalData.group11 CandidateMixedGramData.entry [(11,176),(93,16),(94,16),(95,16),(96,16),(97,16),(98,16),(99,16)] knownCodes
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => (List.not_mem_nil h).elim⟩
  · intro i hi j hj
    change CandidateMixedGramData.entry 11 i j = CandidateMixedGramData.entry 11 j i
    rw [knownEntry11]
    exact CandidateFastGram.Family011.fastSurfaceSymmetric ⟨i,hi⟩ ⟨j,hj⟩
  · intro i _ j _
    change CandidateMixedGramData.entry 93 i j = CandidateMixedGramData.entry 93 j i
    rw [knownEntry93]
  · intro i _ j _
    change CandidateMixedGramData.entry 94 i j = CandidateMixedGramData.entry 94 j i
    rw [knownEntry94]
  · intro i _ j _
    change CandidateMixedGramData.entry 95 i j = CandidateMixedGramData.entry 95 j i
    rw [knownEntry95]
  · intro i _ j _
    change CandidateMixedGramData.entry 96 i j = CandidateMixedGramData.entry 96 j i
    rw [knownEntry96]
  · intro i _ j _
    change CandidateMixedGramData.entry 97 i j = CandidateMixedGramData.entry 97 j i
    rw [knownEntry97]
  · intro i _ j _
    change CandidateMixedGramData.entry 98 i j = CandidateMixedGramData.entry 98 j i
    rw [knownEntry98]
  · intro i _ j _
    change CandidateMixedGramData.entry 99 i j = CandidateMixedGramData.entry 99 j i
    rw [knownEntry99]

end Jacobson.Certificate.Stationarity.FastFeatureGroup11

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup12

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem knownCodes : NumericalData.group12.families.map (fun x => (x.2, x.1.dim)) = [(12,176),(100,16),(101,16),(102,16),(103,16),(104,16),(105,16),(106,16),(107,16),(108,16),(109,16)] := rfl

theorem knownEntry12 : CandidateMixedGramData.entry 12 = CandidateFastGram.Family012.entry := rfl
theorem knownEntry100 : CandidateMixedGramData.entry 100 = (fun _ _ => 0) := rfl
theorem knownEntry101 : CandidateMixedGramData.entry 101 = (fun _ _ => 0) := rfl
theorem knownEntry102 : CandidateMixedGramData.entry 102 = (fun _ _ => 0) := rfl
theorem knownEntry103 : CandidateMixedGramData.entry 103 = (fun _ _ => 0) := rfl
theorem knownEntry104 : CandidateMixedGramData.entry 104 = (fun _ _ => 0) := rfl
theorem knownEntry105 : CandidateMixedGramData.entry 105 = PackedGram.rankArrayEntry CandidateGramData.rows105 := rfl
theorem knownEntry106 : CandidateMixedGramData.entry 106 = PackedGram.rankArrayEntry CandidateGramData.rows106 := rfl
theorem knownEntry107 : CandidateMixedGramData.entry 107 = PackedGram.rankArrayEntry CandidateGramData.rows107 := rfl
theorem knownEntry108 : CandidateMixedGramData.entry 108 = (fun _ _ => 0) := rfl
theorem knownEntry109 : CandidateMixedGramData.entry 109 = (fun _ _ => 0) := rfl

end Jacobson.Certificate.Stationarity.FastFeatureGroup12

namespace Jacobson.Certificate.Stationarity.CandidateFastGram.Family012
open PackedGram
set_option maxHeartbeats 1000000
theorem fastSurfaceSymmetric (i j : Fin 176) : entry i.val j.val = entry j.val i.val :=
  checked.symmetricEntry coefficients entry (by unfold coefficients base; rfl) entry_eq i j
end Jacobson.Certificate.Stationarity.CandidateFastGram.Family012

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup12

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open PackedGram
attribute [local irreducible] CandidateMixedGramData.entry PackedGram.rankArrayEntry NumericalData.group12 CandidateFastGram.Family012.entry

theorem matrix12 : symmetricEntries NumericalData.group12 CandidateMixedGramData.entry := by
  apply symmetricEntries_of_codes NumericalData.group12 CandidateMixedGramData.entry [(12,176),(100,16),(101,16),(102,16),(103,16),(104,16),(105,16),(106,16),(107,16),(108,16),(109,16)] knownCodes
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => (List.not_mem_nil h).elim⟩
  · intro i hi j hj
    change CandidateMixedGramData.entry 12 i j = CandidateMixedGramData.entry 12 j i
    rw [knownEntry12]
    exact CandidateFastGram.Family012.fastSurfaceSymmetric ⟨i,hi⟩ ⟨j,hj⟩
  · intro i _ j _
    change CandidateMixedGramData.entry 100 i j = CandidateMixedGramData.entry 100 j i
    rw [knownEntry100]
  · intro i _ j _
    change CandidateMixedGramData.entry 101 i j = CandidateMixedGramData.entry 101 j i
    rw [knownEntry101]
  · intro i _ j _
    change CandidateMixedGramData.entry 102 i j = CandidateMixedGramData.entry 102 j i
    rw [knownEntry102]
  · intro i _ j _
    change CandidateMixedGramData.entry 103 i j = CandidateMixedGramData.entry 103 j i
    rw [knownEntry103]
  · intro i _ j _
    change CandidateMixedGramData.entry 104 i j = CandidateMixedGramData.entry 104 j i
    rw [knownEntry104]
  · intro i _ j _
    change CandidateMixedGramData.entry 105 i j = CandidateMixedGramData.entry 105 j i
    rw [knownEntry105]
    exact rankArrayEntry_symmetric CandidateGramData.rows105 i j
  · intro i _ j _
    change CandidateMixedGramData.entry 106 i j = CandidateMixedGramData.entry 106 j i
    rw [knownEntry106]
    exact rankArrayEntry_symmetric CandidateGramData.rows106 i j
  · intro i _ j _
    change CandidateMixedGramData.entry 107 i j = CandidateMixedGramData.entry 107 j i
    rw [knownEntry107]
    exact rankArrayEntry_symmetric CandidateGramData.rows107 i j
  · intro i _ j _
    change CandidateMixedGramData.entry 108 i j = CandidateMixedGramData.entry 108 j i
    rw [knownEntry108]
  · intro i _ j _
    change CandidateMixedGramData.entry 109 i j = CandidateMixedGramData.entry 109 j i
    rw [knownEntry109]

end Jacobson.Certificate.Stationarity.FastFeatureGroup12

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup13

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem knownCodes : NumericalData.group13.families.map (fun x => (x.2, x.1.dim)) = [(13,176),(110,16),(111,16),(112,16),(113,16),(114,16)] := rfl

theorem knownEntry13 : CandidateMixedGramData.entry 13 = CandidateFastGram.Family013.entry := rfl
theorem knownEntry110 : CandidateMixedGramData.entry 110 = (fun _ _ => 0) := rfl
theorem knownEntry111 : CandidateMixedGramData.entry 111 = (fun _ _ => 0) := rfl
theorem knownEntry112 : CandidateMixedGramData.entry 112 = (fun _ _ => 0) := rfl
theorem knownEntry113 : CandidateMixedGramData.entry 113 = (fun _ _ => 0) := rfl
theorem knownEntry114 : CandidateMixedGramData.entry 114 = (fun _ _ => 0) := rfl

end Jacobson.Certificate.Stationarity.FastFeatureGroup13

namespace Jacobson.Certificate.Stationarity.CandidateFastGram.Family013
open PackedGram
set_option maxHeartbeats 1000000
theorem fastSurfaceSymmetric (i j : Fin 176) : entry i.val j.val = entry j.val i.val :=
  checked.symmetricEntry coefficients entry (by unfold coefficients base; rfl) entry_eq i j
end Jacobson.Certificate.Stationarity.CandidateFastGram.Family013

namespace Jacobson.Certificate.Stationarity.FastFeatureGroup13

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open PackedGram
attribute [local irreducible] CandidateMixedGramData.entry PackedGram.rankArrayEntry NumericalData.group13 CandidateFastGram.Family013.entry

theorem matrix13 : symmetricEntries NumericalData.group13 CandidateMixedGramData.entry := by
  apply symmetricEntries_of_codes NumericalData.group13 CandidateMixedGramData.entry [(13,176),(110,16),(111,16),(112,16),(113,16),(114,16)] knownCodes
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ h => (List.not_mem_nil h).elim⟩
  · intro i hi j hj
    change CandidateMixedGramData.entry 13 i j = CandidateMixedGramData.entry 13 j i
    rw [knownEntry13]
    exact CandidateFastGram.Family013.fastSurfaceSymmetric ⟨i,hi⟩ ⟨j,hj⟩
  · intro i _ j _
    change CandidateMixedGramData.entry 110 i j = CandidateMixedGramData.entry 110 j i
    rw [knownEntry110]
  · intro i _ j _
    change CandidateMixedGramData.entry 111 i j = CandidateMixedGramData.entry 111 j i
    rw [knownEntry111]
  · intro i _ j _
    change CandidateMixedGramData.entry 112 i j = CandidateMixedGramData.entry 112 j i
    rw [knownEntry112]
  · intro i _ j _
    change CandidateMixedGramData.entry 113 i j = CandidateMixedGramData.entry 113 j i
    rw [knownEntry113]
  · intro i _ j _
    change CandidateMixedGramData.entry 114 i j = CandidateMixedGramData.entry 114 j i
    rw [knownEntry114]

end Jacobson.Certificate.Stationarity.FastFeatureGroup13

#check Jacobson.Certificate.Stationarity.FastFeatureGroup13.matrix13

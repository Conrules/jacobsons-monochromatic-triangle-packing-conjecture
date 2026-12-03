import Jacobson.CertificateAttachmentGenerators
import Jacobson.VarianceFeatureMoves.Geometry
import Jacobson.VarianceFeatureMoves.StationarityFastMatrices
import Jacobson.StationarityIntegerCosets.Tables
import Jacobson.CertificateRootedPoseCompression

namespace Jacobson.Certificate.Stationarity.FastAttachmentInvariance
open IntegerCosets
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open RootNumerics.PoseCompression RootNumerics.AttachmentPoses
structure TableCertificates : Prop where
  table00 : IntegerTables.table00.Correct NumericalData.group00 CandidateMixedGramData.entry
  table01 : IntegerTables.table01.Correct NumericalData.group01 CandidateMixedGramData.entry
  table02 : IntegerTables.table02.Correct NumericalData.group02 CandidateMixedGramData.entry
  table03 : IntegerTables.table03.Correct NumericalData.group03 CandidateMixedGramData.entry
  table04 : IntegerTables.table04.Correct NumericalData.group04 CandidateMixedGramData.entry
  table05 : IntegerTables.table05.Correct NumericalData.group05 CandidateMixedGramData.entry
  table06 : IntegerTables.table06.Correct NumericalData.group06 CandidateMixedGramData.entry
  table07 : IntegerTables.table07.Correct NumericalData.group07 CandidateMixedGramData.entry
  table08 : IntegerTables.table08.Correct NumericalData.group08 CandidateMixedGramData.entry
  table09 : IntegerTables.table09.Correct NumericalData.group09 CandidateMixedGramData.entry
  table10 : IntegerTables.table10.Correct NumericalData.group10 CandidateMixedGramData.entry
  table11 : IntegerTables.table11.Correct NumericalData.group11 CandidateMixedGramData.entry
  table12 : IntegerTables.table12.Correct NumericalData.group12 CandidateMixedGramData.entry
  table13 : IntegerTables.table13.Correct NumericalData.group13 CandidateMixedGramData.entry

def AttachmentInvariance : Prop :=
  (∀ p ∈ subgroup0, Symmetric tables0 p) ∧ (∀ p ∈ subgroup2, Symmetric tables2 p) ∧
    (∀ p ∈ subgroup4, Symmetric tables4 p)
private theorem generator0_invariant (states : TableCertificates) (g : Fin 3) : Symmetric tables0 (generator0 g) := by
  fin_cases g
  · apply symmetric_of_tables
    intro t ht m w
    simp only [tables0, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst t
    exact FeatureSymmetry.table_move_of_correct VarianceFeatureMoves.move0_0 IntegerTables.table00 NumericalData.group00 false CandidateMixedGramData.entry states.table00 FastFeatureMoves.matrix00 VarianceFeatureMoves.geometry00_0 (by decide +kernel) m w
  · apply symmetric_of_tables
    intro t ht m w
    simp only [tables0, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst t
    exact FeatureSymmetry.table_move_of_correct VarianceFeatureMoves.move0_1 IntegerTables.table00 NumericalData.group00 false CandidateMixedGramData.entry states.table00 FastFeatureMoves.matrix00 VarianceFeatureMoves.geometry00_1 (by decide +kernel) m w
  · apply symmetric_of_tables
    intro t ht m w
    simp only [tables0, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst t
    exact FeatureSymmetry.table_move_of_correct VarianceFeatureMoves.move0_2 IntegerTables.table00 NumericalData.group00 true CandidateMixedGramData.entry states.table00 FastFeatureMoves.matrix00 VarianceFeatureMoves.geometry00_2 (by decide +kernel) m w

private theorem generated0_invariant (states : TableCertificates) (supported : SupportedTables tables0 15)
    {h : Array Nat} (member : h ∈ subgroup0) : Symmetric tables0 h := by
  have valid : ∀ i : Fin 3, checkValid (generator0 i) = true := by decide +kernel
  have initial : ∀ p ∈ generators0, Valid p ∧ Symmetric tables0 p := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨valid_of_check (valid i), generator0_invariant states i⟩
  exact (generated_valid_symmetric tables0 supported initial
    (subgroup0_generated member)).2

private theorem generator2_invariant (states : TableCertificates) (g : Fin 2) : Symmetric tables2 (generator2 g) := by
  fin_cases g
  · apply symmetric_of_tables
    intro t ht m w
    simp only [tables2, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact FeatureSymmetry.table_move_of_correct VarianceFeatureMoves.move2_0 IntegerTables.table01 NumericalData.group01 false CandidateMixedGramData.entry states.table01 FastFeatureMoves.matrix01 VarianceFeatureMoves.geometry01_0 (by decide +kernel) m w
    · exact FeatureSymmetry.table_move_of_correct VarianceFeatureMoves.move2_0 IntegerTables.table02 NumericalData.group02 false CandidateMixedGramData.entry states.table02 FastFeatureMoves.matrix02 VarianceFeatureMoves.geometry02_0 (by decide +kernel) m w
  · apply symmetric_of_tables
    intro t ht m w
    simp only [tables2, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact FeatureSymmetry.table_move_of_correct VarianceFeatureMoves.move2_1 IntegerTables.table01 NumericalData.group01 true CandidateMixedGramData.entry states.table01 FastFeatureMoves.matrix01 VarianceFeatureMoves.geometry01_1 (by decide +kernel) m w
    · exact FeatureSymmetry.table_move_of_correct VarianceFeatureMoves.move2_1 IntegerTables.table02 NumericalData.group02 true CandidateMixedGramData.entry states.table02 FastFeatureMoves.matrix02 VarianceFeatureMoves.geometry02_1 (by decide +kernel) m w

private theorem generated2_invariant (states : TableCertificates) (supported : SupportedTables tables2 15)
    {h : Array Nat} (member : h ∈ subgroup2) : Symmetric tables2 h := by
  have valid : ∀ i : Fin 2, checkValid (generator2 i) = true := by decide +kernel
  have initial : ∀ p ∈ generators2, Valid p ∧ Symmetric tables2 p := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨valid_of_check (valid i), generator2_invariant states i⟩
  exact (generated_valid_symmetric tables2 supported initial
    (subgroup2_generated member)).2

private theorem generator4_invariant (states : TableCertificates) (g : Fin 1) : Symmetric tables4 (generator4 g) := by
  fin_cases g
  · apply symmetric_of_tables
    intro t ht m w
    simp only [tables4, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact FeatureSymmetry.table_move_of_correct VarianceFeatureMoves.move4_0 IntegerTables.table03 NumericalData.group03 true CandidateMixedGramData.entry states.table03 FastFeatureMoves.matrix03 VarianceFeatureMoves.geometry03_0 (by decide +kernel) m w
    · exact FeatureSymmetry.table_move_of_correct VarianceFeatureMoves.move4_0 IntegerTables.table04 NumericalData.group04 true CandidateMixedGramData.entry states.table04 FastFeatureMoves.matrix04 VarianceFeatureMoves.geometry04_0 (by decide +kernel) m w
    · exact FeatureSymmetry.table_move_of_correct VarianceFeatureMoves.move4_0 IntegerTables.table05 NumericalData.group05 true CandidateMixedGramData.entry states.table05 FastFeatureMoves.matrix05 VarianceFeatureMoves.geometry05_0 (by decide +kernel) m w
    · exact FeatureSymmetry.table_move_of_correct VarianceFeatureMoves.move4_0 IntegerTables.table06 NumericalData.group06 true CandidateMixedGramData.entry states.table06 FastFeatureMoves.matrix06 VarianceFeatureMoves.geometry06_0 (by decide +kernel) m w
    · exact FeatureSymmetry.table_move_of_correct VarianceFeatureMoves.move4_0 IntegerTables.table07 NumericalData.group07 true CandidateMixedGramData.entry states.table07 FastFeatureMoves.matrix07 VarianceFeatureMoves.geometry07_0 (by decide +kernel) m w
    · exact FeatureSymmetry.table_move_of_correct VarianceFeatureMoves.move4_0 IntegerTables.table08 NumericalData.group08 true CandidateMixedGramData.entry states.table08 FastFeatureMoves.matrix08 VarianceFeatureMoves.geometry08_0 (by decide +kernel) m w
    · exact FeatureSymmetry.table_move_of_correct VarianceFeatureMoves.move4_0 IntegerTables.table09 NumericalData.group09 true CandidateMixedGramData.entry states.table09 FastFeatureMoves.matrix09 VarianceFeatureMoves.geometry09_0 (by decide +kernel) m w
    · exact FeatureSymmetry.table_move_of_correct VarianceFeatureMoves.move4_0 IntegerTables.table10 NumericalData.group10 true CandidateMixedGramData.entry states.table10 FastFeatureMoves.matrix10 VarianceFeatureMoves.geometry10_0 (by decide +kernel) m w
    · exact FeatureSymmetry.table_move_of_correct VarianceFeatureMoves.move4_0 IntegerTables.table11 NumericalData.group11 true CandidateMixedGramData.entry states.table11 FastFeatureMoves.matrix11 VarianceFeatureMoves.geometry11_0 (by decide +kernel) m w
    · exact FeatureSymmetry.table_move_of_correct VarianceFeatureMoves.move4_0 IntegerTables.table12 NumericalData.group12 true CandidateMixedGramData.entry states.table12 FastFeatureMoves.matrix12 VarianceFeatureMoves.geometry12_0 (by decide +kernel) m w
    · exact FeatureSymmetry.table_move_of_correct VarianceFeatureMoves.move4_0 IntegerTables.table13 NumericalData.group13 true CandidateMixedGramData.entry states.table13 FastFeatureMoves.matrix13 VarianceFeatureMoves.geometry13_0 (by decide +kernel) m w

private theorem generated4_invariant (states : TableCertificates) (supported : SupportedTables tables4 15)
    {h : Array Nat} (member : h ∈ subgroup4) : Symmetric tables4 h := by
  have valid : ∀ i : Fin 1, checkValid (generator4 i) = true := by decide +kernel
  have initial : ∀ p ∈ generators4, Valid p ∧ Symmetric tables4 p := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨valid_of_check (valid i), generator4_invariant states i⟩
  exact (generated_valid_symmetric tables4 supported initial
    (subgroup4_generated member)).2

theorem attachment_invariance_of_tables (states : TableCertificates)
    (bound : tablesBounded IntegerTables.tables ((2:Int)^72) = true) : AttachmentInvariance := by
  have h := bound
  rw [tables_split] at h
  simp only [tablesBounded, List.all_append, Bool.and_eq_true_iff] at h
  obtain ⟨⟨h0, h2⟩, h4⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    exact generated0_invariant states (supportedTables_of_bounded tables0 _ (by positivity) h0) hp
  · intro p hp
    exact generated2_invariant states (supportedTables_of_bounded tables2 _ (by positivity) h2) hp
  · intro p hp
    exact generated4_invariant states (supportedTables_of_bounded tables4 _ (by positivity) h4) hp


#print axioms attachment_invariance_of_tables

end Jacobson.Certificate.Stationarity.FastAttachmentInvariance

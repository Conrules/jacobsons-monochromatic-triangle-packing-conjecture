import Jacobson.StationaritySelectedAttachments.FastInvariance
import Jacobson.StationarityIntegerMixedStates.ActiveComplete
import Jacobson.StationarityIntegerMixedStates.Coverage
import Jacobson.StationarityIntegerTables.Bounds
import Jacobson.CertificateDirectCosetRootRows
import Jacobson.CertificateStationarityCandidateMixedGramPSD

namespace Jacobson.Certificate.Stationarity.GeometricRootBound

open RootNumerics IntegerCosets Flags Orbits Local Sampling Relabeling MeasureTheory IntegerMixedStates
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private theorem tables : FastAttachmentInvariance.TableCertificates where
  table00 := ActiveCore.realized00.2
  table01 := bulkCorrect01
  table02 := activeCorrect02
  table03 := ActiveCore.realized03.2
  table04 := ActiveSupplement.realized04.2
  table05 := ActiveSupplement.realized05.2
  table06 := ActiveSupplement.realized06.2
  table07 := ActiveSupplement.realized07.2
  table08 := ActiveSupplement.realized08.2
  table09 := ActiveSupplement.realized09.2
  table10 := ActiveSupplement.realized10.2
  table11 := ActiveSupplement.realized11.2
  table12 := ActiveSupplement.realized12.2
  table13 := ActiveSupplement.realized13.2

theorem pose_symmetries : FastAttachmentInvariance.AttachmentInvariance :=
  FastAttachmentInvariance.attachment_invariance_of_tables tables IntegerTables.bounded

/-- Recover the pose symmetries from the rooted Gram forms and all fourteen
state tables. The subgroup argument applies to every weighting of a host. -/
theorem all_masks (mask : Nat) (w : Nat → ℝ) :
    DirectCoset.compressedValue tables0 tables2 tables4 mask w =
      polynomialValue w (rootedHostPolynomial CandidateMixedGram.families mask) := by
  obtain ⟨i0,i2,i4⟩ := pose_symmetries
  have bounded := IntegerCosets.tables_split ▸ IntegerTables.bounded
  exact DirectCoset.root_sum CandidateMixedGram.lookups NumericalData.families NumericalData.groups
    tables0 tables2 tables4 CandidateMixedGramData.entry CandidateMixedGram.numerical_families_exact
    CandidateMixedGram.numerical_entries_exact family_coverage
    (IntegerCosets.tables_split ▸ ActiveComplete.realized) _ (by decide +kernel) bounded i0 i2 i4 mask w

end Jacobson.Certificate.Stationarity.GeometricRootBound

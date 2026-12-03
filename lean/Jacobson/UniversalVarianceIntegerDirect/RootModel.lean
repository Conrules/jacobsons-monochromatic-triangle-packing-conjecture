import Jacobson.CertificateDirectCosetRootRows
import Jacobson.UniversalVarianceIntegerCosets.Invariance
import Jacobson.UniversalVarianceIntegerMixedStates.Coverage
import Jacobson.UniversalVarianceIntegerTables.Bounds
import Jacobson.UniversalVarianceIntegerMixedStates.ActiveComplete
import Jacobson.CertificateUniversalVarianceCandidateMixedGramPSD

namespace Jacobson.Certificate.UniversalVariance.IntegerDirect.RootModel
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open IntegerCosets Flags Local
theorem all_masks (mask : Nat) (w : Nat → ℝ) :
    DirectCoset.compressedValue tables0 tables2 tables4 mask w =
      polynomialValue w (rootedHostPolynomial CandidateMixedGram.families mask) := by
  obtain ⟨i0,i2,i4⟩ := IntegerCosets.attachment_invariance
  have bounded := IntegerCosets.tables_split ▸ IntegerTables.bounded
  exact DirectCoset.root_sum CandidateMixedGram.lookups NumericalData.families NumericalData.groups
    tables0 tables2 tables4 CandidateMixedGramData.entry CandidateMixedGram.numerical_families_exact
    CandidateMixedGram.numerical_entries_exact IntegerMixedStates.family_coverage
    (IntegerCosets.tables_split ▸ IntegerMixedStates.ActiveComplete.realized) _ (by decide +kernel) bounded i0 i2 i4 mask w
#print axioms all_masks

end Jacobson.Certificate.UniversalVariance.IntegerDirect.RootModel

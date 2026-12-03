import Jacobson.CertificateTwoRootAllowances
import Jacobson.CertificateUniversalVarianceBlockRootBound
import Jacobson.CertificateStationarityBlockRootBound

/-! Terminal assembly for the proposed integer Gram witnesses. Building this
module requires the concrete state, host, and degree checks in its imports. -/
namespace Jacobson.Manuscript

open MomentLimit MeasureTheory

theorem asymptotic_of_frozen_integer_certificates : JacobsonAsymptotic := by
  apply asymptotic_of_two_root_allowances
  · intro E _ _ _ _
    exact Certificate.UniversalVariance.BlockRootBound.root_bound E.model
  · intro E _ _ _ _
    exact Certificate.Stationarity.BlockRootBound.root_bound E.model

end Jacobson.Manuscript

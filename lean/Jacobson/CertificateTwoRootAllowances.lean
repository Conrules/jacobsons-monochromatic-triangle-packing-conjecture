import Jacobson.CertificateCheckedSourceResidualReduction
import Jacobson.CertificateStationarityActualLocalSign

namespace Jacobson.Manuscript

theorem original_stationary_residual_positive : StationaryResidualPositive := by
  intro E _ _ _ fees
  exact Certificate.Stationarity.original_residual_positive E fees

/-- The two rooted inequalities for the source certificate suffice for asymptotic packing. -/
theorem asymptotic_of_two_root_allowances
    (universal : UniversalRootAllowance) (stationary : StationaryRootAllowance) : JacobsonAsymptotic :=
  asymptotic_of_checked_source_residuals universal stationary original_stationary_residual_positive

end Jacobson.Manuscript

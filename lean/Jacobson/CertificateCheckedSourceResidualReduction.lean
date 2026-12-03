import Jacobson.CertificateSourceResidualReduction
import Jacobson.CertificateStationarityDegreeAttachmentCertified

namespace Jacobson.Manuscript

theorem asymptotic_of_checked_source_residuals (u : UniversalRootAllowance) (s : StationaryRootAllowance)
    (expansion : StationaryResidualPositive) : JacobsonAsymptotic :=
  asymptotic_of_source_residuals Certificate.Stationarity.Degree.Compression.exactRows u s expansion

#print axioms asymptotic_of_checked_source_residuals

end Jacobson.Manuscript

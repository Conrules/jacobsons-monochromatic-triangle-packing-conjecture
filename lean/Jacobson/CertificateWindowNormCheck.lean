import Jacobson.CertificateRootedStateComparison

namespace Jacobson.Certificate.RootNumerics

/-- The data-only form of the state window norm test used by the pose checker. -/
def windowNormOK (w : StateWindow) (limit : Int) : Bool :=
  w.rows.toList.all fun row => row.toList.all fun p =>
    PackedPolynomial.legal p && decide (PackedPolynomial.coefficientNorm p ≤ limit)

end Jacobson.Certificate.RootNumerics

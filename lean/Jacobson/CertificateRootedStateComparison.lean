import Jacobson.CertificateRootedStateTable
import Jacobson.CertificatePackedKernel

namespace Jacobson.Certificate.RootNumerics

/-- Test equality of two quadratic state polynomials by encoding their coefficients
in disjoint binary lanes. Both norm bounds are part of the test. -/
def checkWindowPacked (bits : Nat) (group : Group) (window : StateWindow)
    (entry : Entry) : Bool :=
  (List.range window.rows.size).all fun row =>
    (List.range (2 ^ group.layout.right.length)).all fun column =>
      PackedPolynomial.matchesPacked bits (window.atOffset row column)
        (group.atCodes entry (window.first + row) column)

end Jacobson.Certificate.RootNumerics

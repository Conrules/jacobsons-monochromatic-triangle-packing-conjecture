import Jacobson.CertificateActiveIndexKernel

namespace Jacobson.Certificate.RootNumerics.ActiveIndex

/-- Check a specified list of attachment words before transporting along a
proved symmetry of the bound state table and original rooted features. -/
def checkPairs (g : Group) (t : StateTable) (ids order : List Nat) (e : Entry)
    (pairs : List (Nat × Nat)) : Bool :=
  pairs.all fun p => cell order (t.atCodes p.1 p.2) (raw g ids e p.1 p.2)

theorem checkPairs_append (g : Group) (t : StateTable) (ids order : List Nat) (e : Entry)
    (p q : List (Nat × Nat)) :
    checkPairs g t ids order e (p ++ q) = (checkPairs g t ids order e p && checkPairs g t ids order e q) :=
  by simp only [checkPairs, List.all_append]

end Jacobson.Certificate.RootNumerics.ActiveIndex

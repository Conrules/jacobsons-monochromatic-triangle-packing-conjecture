import Jacobson.CertificateRepresentativeCellsKernel
import Jacobson.CertificateActiveIndexSound

namespace Jacobson.Certificate.RootNumerics.ActiveIndex

theorem checked_pair {g : Group} {t : StateTable} {ids order : List Nat}
    {e : Entry} {pairs : List (Nat × Nat)}
    (zero : ∀ i ∈ g.families.map Prod.snd, ids.contains i = false → e i = fun _ _ => 0)
    (reorders : order.Perm (List.range order.length)) (verified : checkPairs g t ids order e pairs = true)
    (l r : Nat) (mem : (l,r) ∈ pairs) (w : Nat → ℝ) :
    polynomialValue w (t.atCodes l r) = polynomialValue w (g.atCodes e l r) :=
  cell_value zero reorders (List.all_eq_true.mp verified (l,r) mem) w

#print axioms checked_pair
end Jacobson.Certificate.RootNumerics.ActiveIndex

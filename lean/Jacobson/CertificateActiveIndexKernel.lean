import Jacobson.CertificateActiveStateKernel
import Jacobson.CertificateAttachmentIndexKernel

namespace Jacobson.Certificate.RootNumerics.ActiveIndex

def raw (g : Group) (ids : List Nat) (e : Entry) (l r : Nat) : Polynomial :=
  (g.families.filter (fun f => ids.contains f.2)).flatMap
    fun (f,i) => f.orientAt (e i) g.rootMask l r

def cell (order : List Nat) (expected source : Polynomial) : Bool :=
  (source.length == order.length) &&
    ((mergeAdjacent (gatherMoveTerms order source)).filter (fun t => t.2 != 0) == expected)

def check (ids order : List Nat) (g : Group) (window : StateWindow) (e : Entry) : Bool :=
  (List.range window.rows.size).all fun l => (List.range (2 ^ g.layout.right.length)).all fun r =>
    cell order (window.atOffset l r) (raw g ids e (window.first+l) r)

end Jacobson.Certificate.RootNumerics.ActiveIndex

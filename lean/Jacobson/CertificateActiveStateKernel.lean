import Jacobson.CertificateRootedWindowStream

namespace Jacobson.Certificate.RootNumerics.ActiveState

def activeCodes (g : Group) (ids : List Nat) (e : Entry) (l r : Nat) : Polynomial :=
  ((g.families.filter (fun f => ids.contains f.2)).flatMap
    fun (f,i) => f.orientAt (e i) g.rootMask l r).filter (fun t => t.2 != 0)

def check (bits : Nat) (ids : List Nat) (g : Group) (window : StateWindow) (e : Entry) : Bool :=
  (List.range window.rows.size).all fun l => (List.range (2 ^ g.layout.right.length)).all fun r =>
    StateStream.matchesPackedFused bits (window.atOffset l r) (activeCodes g ids e (window.first+l) r)

end Jacobson.Certificate.RootNumerics.ActiveState

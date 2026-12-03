import Jacobson.CertificateRootedStateComparison

/-! Traverse each sparse state polynomial once to check its legality, norm and encoding. -/
namespace Jacobson.Certificate.RootNumerics.StateStream
open PackedPolynomial

def collect (bits : Nat) (norm code : Int) :
    Polynomial → Option (Int × Int)
  | [] => some (norm,code)
  | term::rest =>
    match legalMonomial term.1 with
    | false => none
    | true => collect bits (norm + max term.2 (-term.2)) (code + Int.shiftLeft term.2 (bits * slot term.1)) rest

def matchesPackedFused (bits : Nat) (left right : Polynomial) : Bool :=
  match collect bits 0 0 left, collect bits 0 0 right with
  | some (a,c), some (b,d) => decide (a + b < (2:Int)^bits) && (c == d)
  | _, _ => false

def check (bits : Nat) (g : Group) (w : StateWindow) (entry : Entry) : Bool :=
  (List.range w.rows.size).all fun row => (List.range (2 ^ g.layout.right.length)).all fun col =>
    matchesPackedFused bits (w.atOffset row col) (g.atCodes entry (w.first+row) col)

end Jacobson.Certificate.RootNumerics.StateStream

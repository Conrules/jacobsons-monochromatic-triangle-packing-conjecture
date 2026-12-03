import Jacobson.CertificateRootedNumerics

/-! Integer-only checker for bounded quadratic coefficient witnesses. -/

namespace Jacobson.Certificate.PackedPolynomial

open RootNumerics

def coefficientSlots : Nat := 241

def slot : List Nat → Nat
  | [] => 0
  | [i] => 1 + i
  | [i,j] => 16 + 15*i + j
  | _ => coefficientSlots

def slotMonomial (i : Nat) : List Nat :=
  if i = 0 then [] else if i < 16 then [i-1] else [(i-16)/15,(i-16)%15]

def legalMonomial (m : List Nat) : Bool :=
  decide (slot m < coefficientSlots) && (slotMonomial (slot m) == m)

def legal (p : Polynomial) : Bool :=
  p.all fun t => legalMonomial t.1

def coefficientNorm (p : Polynomial) : Int :=
  (p.map fun t => max t.2 (-t.2)).sum

def encodeTerms (bits : Nat) (p : Polynomial) : Int :=
  (p.map fun t => Int.shiftLeft t.2 (bits * slot t.1)).sum

def matchesPacked (bits : Nat) (left right : Polynomial) : Bool :=
  legal left && legal right &&
    decide (coefficientNorm left + coefficientNorm right < (2:Int)^bits) &&
    (encodeTerms bits left == encodeTerms bits right)

/-- Use a previously proved bound and legality for the second polynomial. -/
def matchesPackedBounded (bits : Nat) (limit : Int) (left right : Polynomial) : Bool :=
  legal left && decide (coefficientNorm left + limit < (2:Int)^bits) &&
    (encodeTerms bits left == encodeTerms bits right)

end Jacobson.Certificate.PackedPolynomial

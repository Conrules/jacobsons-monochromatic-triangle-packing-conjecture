import Jacobson.CertificateRootedWindowStream
import Jacobson.CertificateRootedStateComparisonSound

namespace Jacobson.Certificate.RootNumerics.StateStream

open PackedPolynomial

private theorem legal_cons (term : List Nat × Int) (rest : Polynomial) :
    legal (term :: rest) = (legalMonomial term.1 && legal rest) := rfl

private theorem collect_eq (bits : Nat) (norm code : Int) (p : Polynomial) :
    collect bits norm code p = (match legal p with
      | false => none
      | true => some (norm + coefficientNorm p, code + encodeTerms bits p)) := by
  induction p generalizing norm code with
  | nil => simp [collect, legal, coefficientNorm, encodeTerms]
  | cons term rest ih =>
    cases h : legalMonomial term.1 <;>
      simp [collect, legal_cons, h, coefficientNorm, encodeTerms, ih, add_assoc]

theorem matches_eq (bits : ℕ) (a b : Polynomial) :
    StateStream.matchesPackedFused bits a b = PackedPolynomial.matchesPacked bits a b := by
  simp only [StateStream.matchesPackedFused, collect_eq, zero_add, PackedPolynomial.matchesPacked]
  cases hl : legal a <;> cases hr : legal b <;> simp_all

theorem check_eq (bits : ℕ) (g : Group) (w : StateWindow) (e : Entry) :
    check bits g w e = checkWindowPacked bits g w e := by
  simp only [check, checkWindowPacked, matches_eq]

theorem values_correct {bits : Nat} {g : Group} {w : StateWindow} {e : Entry}
    (h : check bits g w e = true) : w.ValuesCorrect g e := by
  rw [check_eq] at h
  exact StateWindow.values_of_packed h

end Jacobson.Certificate.RootNumerics.StateStream

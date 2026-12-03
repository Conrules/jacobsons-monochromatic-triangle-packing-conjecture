import Jacobson.CertificateLocal
import Mathlib.Tactic.Linarith

/-! Upper error bounds for quadratic rows in the original monomial order.
The constant coordinate has its actual sign. Every other coordinate ranges
from zero to the mass of the same host. -/
namespace Jacobson.Certificate.RootRowTolerance

open Orbits Local

def differences (d k : Int) (a b : List Int) : List Int :=
  List.zipWith (fun x y => d*x-k*y) a b

def positiveTail (a : List Int) : Int := (a.map (fun x => max x 0)).sum

def upperCharge : List Int → Int
  | [] => 0
  | c :: cs => c + positiveTail cs

def rowCheck (d k budget : Int) (original proposed : RawHost) : Bool :=
  (!original.degreeThree && !proposed.degreeThree) &&
    ((original.mask == proposed.mask) && (original.coefficients.length == proposed.coefficients.length)) &&
    decide (upperCharge (differences d k original.coefficients proposed.coefficients) ≤ budget)

def rowsCheck (d k bound : Int) : List RawHost → List RawHost → Bool
  | [], [] => true
  | x :: xs, y :: ys => rowCheck d k bound x y && rowsCheck d k bound xs ys
  | _, _ => false

theorem rowsCheck_sound {d k bound : Int} (xs ys : List RawHost)
    (h : rowsCheck d k bound xs ys = true) :
    List.Forall₂ (fun a b => rowCheck d k bound a b = true) xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons _ _ => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have parts := Bool.and_eq_true_iff.mp h
      exact .cons parts.1 (ih ys parts.2)

private def dot (v : MomentFunction) (mask : Nat) (ms : List Monomial) (xs : List Int) : ℝ :=
  evaluateHostPolynomial v mask (ms.zip xs)

private theorem dot_cons (v : MomentFunction) (mask : Nat) (m : Monomial) (ms : List Monomial)
    (x : Int) (xs : List Int) :
    dot v mask (m :: ms) (x :: xs) = (x : ℝ)*v ⟨mask,m⟩ + dot v mask ms xs := rfl

private theorem dot_diff (v : MomentFunction) (mask : Nat) (d k : Int)
    (ms : List Monomial) (xs ys : List Int) (lengths : xs.length = ys.length) :
    (d : ℝ)*dot v mask ms xs - (k : ℝ)*dot v mask ms ys =
      dot v mask ms (differences d k xs ys) := by
  induction ms generalizing xs ys with
  | nil => simp [dot,evaluateHostPolynomial]
  | cons m ms ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => simp [differences,dot,evaluateHostPolynomial]
      | cons y ys => simp at lengths
    | cons x xs =>
      cases ys with
      | nil => simp at lengths
      | cons y ys =>
        have tail := ih xs ys (by simpa using lengths)
        unfold differences at tail ⊢
        simp only [List.zipWith_cons_cons, dot_cons, Int.cast_sub, Int.cast_mul]
        rw [← tail]
        ring

private theorem tail_bound (v : MomentFunction) (hv : Box v) (mask : Nat)
    (ms : List Monomial) (xs : List Int) :
    dot v mask ms xs ≤ (positiveTail xs : ℝ) * v ⟨mask,[]⟩ := by
  induction xs generalizing ms with
  | nil => simp [dot,evaluateHostPolynomial,positiveTail]
  | cons x xs ih =>
    have pos : 0 ≤ (positiveTail (x :: xs) : ℝ) := by
      exact_mod_cast (List.sum_nonneg (fun a ha => by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
        exact le_max_right y 0) : 0 ≤ positiveTail (x :: xs))
    cases ms with
    | nil =>
      exact (show dot v mask [] (x :: xs) = 0 from rfl).le.trans
        (mul_nonneg pos (hv mask []).1)
    | cons m ms =>
      have z := hv mask m
      have c : (x : ℝ)*v ⟨mask,m⟩ ≤ (max x 0 : ℝ)*v ⟨mask,[]⟩ :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) z.1).trans
          (mul_le_mul_of_nonneg_left z.2 (le_max_right _ _))
      rw [dot_cons]
      simpa only [positiveTail,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_max,
        Int.cast_zero,add_mul] using add_le_add c (ih ms)

private theorem first_bound (v : MomentFunction) (hv : Box v) (mask : Nat)
    (ms : List Monomial) (xs : List Int) :
    dot v mask ([] :: ms) xs ≤ (upperCharge xs : ℝ)*v ⟨mask,[]⟩ := by
  cases xs with
  | nil => simp [dot,evaluateHostPolynomial,upperCharge]
  | cons x xs =>
    rw [dot_cons, upperCharge, Int.cast_add, add_mul]
    exact add_le_add le_rfl (tail_bound v hv mask ms xs)

theorem row_bound {d k budget : Int} {a b : RawHost} (checked : rowCheck d k budget a b = true)
    (v : MomentFunction) (hv : Box v) :
    (d : ℝ)*a.rawValue v ≤ (k : ℝ)*b.rawValue v + (budget : ℝ)*v ⟨a.mask,[]⟩ := by
  obtain ⟨info, charge⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨degrees, shape⟩ := Bool.and_eq_true_iff.mp info
  obtain ⟨da, db⟩ := Bool.and_eq_true_iff.mp degrees
  obtain ⟨masks, lengths⟩ := Bool.and_eq_true_iff.mp shape
  have ha : a.degreeThree = false := by simpa using da
  have hb : b.degreeThree = false := by simpa using db
  have hm := beq_iff_eq.mp masks
  have hl := beq_iff_eq.mp lengths
  have de := dot_diff v a.mask d k Projected.quadraticMonomials a.coefficients b.coefficients hl
  have hc : (upperCharge (differences d k a.coefficients b.coefficients) : ℝ) ≤ budget := by
    exact_mod_cast of_decide_eq_true charge
  have h := first_bound v hv a.mask Projected.quadraticMonomials.tail
    (differences d k a.coefficients b.coefficients)
  change dot v a.mask Projected.quadraticMonomials _ ≤ _ at h
  have bound := (de.le.trans h).trans (mul_le_mul_of_nonneg_right hc (hv a.mask []).1)
  rw [rawValue_eq_polynomial, rawValue_eq_polynomial]
  simpa only [rawHostPolynomial, RawHost.basis, ha, hb, Bool.false_eq_true, if_false, ← hm,
    dot] using (sub_le_iff_le_add'.mp bound)

theorem sum_bound {d k bound : Int} {original proposed : List RawHost}
    (rows : List.Forall₂ (fun a b => rowCheck d k bound a b = true) original proposed)
    (v : MomentFunction) (hv : Box v) :
    (d : ℝ)*(original.map fun h => h.rawValue v).sum ≤
      (k : ℝ)*(proposed.map fun h => h.rawValue v).sum +
        (bound : ℝ)*(original.map fun h => v ⟨h.mask,[]⟩).sum := by
  induction rows with
  | nil => simp
  | cons chk _ ih =>
    have h := row_bound chk v hv
    simp only [List.map_cons,List.sum_cons,mul_add]
    linarith only [h,ih]

#print axioms sum_bound

end Jacobson.Certificate.RootRowTolerance

import Jacobson.CertificateAssembly
import Mathlib.Tactic.Ring

/-! Split the conditional rows into the degree component and a small
remainder. The remainder only uses the ordinary box inequalities. -/
namespace Jacobson.Certificate.Stationarity.ConditionCharge

open Orbits Local Assembly

def difference (target degree : RawHost) : RawHost :=
  ⟨target.mask, target.degreeThree, List.zipWith (· - ·) target.coefficients degree.coefficients⟩

def remainder : List RawHost → List RawHost → List RawHost
  | _, [] => []
  | [], targets => targets
  | degree :: degrees, target :: targets => difference target degree :: remainder degrees targets

def splitCheck : List RawHost → List RawHost → Bool
  | [], _ => true
  | _ :: _, [] => false
  | degree :: degrees, target :: targets =>
      checkHostSum target [degree, difference target degree] && splitCheck degrees targets

theorem split_value (degrees targets : List RawHost) (checked : splitCheck degrees targets = true)
    (value : MomentFunction) :
    (targets.map fun r => r.rawValue value).sum =
      (degrees.map fun r => r.rawValue value).sum +
        ((remainder degrees targets).map fun r => r.rawValue value).sum := by
  induction degrees generalizing targets with
  | nil => cases targets <;> simp [remainder]
  | cons degree degrees ih =>
      cases targets with
      | nil => simp [splitCheck] at checked
      | cons target targets =>
          obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp checked
          have head := checkHostSum_sound target [degree, difference target degree] first value
          simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero] at head
          simp only [List.map_cons, List.sum_cons, remainder, head, ih targets rest] <;> ring

def polynomialCharge (p : SparsePolynomial) : Int :=
  (p.map fun term => max 0 term.2).sum

def rowCharge (host : RawHost) : Int := polynomialCharge (rawHostPolynomial host)

private theorem evaluate_le_charge (value : MomentFunction) (mask : Nat)
    (p : SparsePolynomial) (bounds : ∀ m, 0 ≤ value ⟨mask, m⟩ ∧ value ⟨mask, m⟩ ≤ 1) :
    evaluateHostPolynomial value mask p ≤ (polynomialCharge p : ℝ) := by
  induction p with
  | nil => simp [evaluateHostPolynomial, polynomialCharge]
  | cons term rest ih =>
      obtain ⟨m, c⟩ := term
      have h₁ : (c : ℝ) ≤ ((max 0 c : Int) : ℝ) := by exact_mod_cast le_max_right (0 : Int) c
      have h₂ : (0 : ℝ) ≤ ((max 0 c : Int) : ℝ) := by exact_mod_cast le_max_left (0 : Int) c
      have term_le : (c : ℝ) * value ⟨mask, m⟩ ≤ ((max 0 c : Int) : ℝ) :=
        (mul_le_mul_of_nonneg_right h₁ (bounds m).1).trans
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (bounds m).2 h₂)
      simp only [evaluateHostPolynomial, polynomialCharge, List.map_cons, List.sum_cons, Int.cast_add]
        at ih ⊢
      exact add_le_add term_le ih

theorem sum_le_charge (rows : List RawHost) (value : MomentFunction)
    (bounds : ∀ r ∈ rows, ∀ m, 0 ≤ value ⟨r.mask, m⟩ ∧ value ⟨r.mask, m⟩ ≤ 1) :
    (rows.map fun r => r.rawValue value).sum ≤ ((rows.map rowCharge).sum : ℝ) := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    apply add_le_add
    · rw [rawValue_eq_polynomial]
      exact evaluate_le_charge value row.mask (rawHostPolynomial row) (bounds row List.mem_cons_self)
    · exact ih (fun r member => bounds r (List.mem_cons_of_mem _ member))


#print axioms split_value
#print axioms sum_le_charge

end Jacobson.Certificate.Stationarity.ConditionCharge

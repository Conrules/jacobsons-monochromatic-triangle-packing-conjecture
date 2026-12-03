import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Forall2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace Jacobson.Certificate

/-- Coefficients that contribute to one orbit of the constant monomial and to
each orbit of a nonconstant monomial. Every nonconstant moment is in the
interval from zero to the constant moment of its host. -/
structure OrbitGroup where
  constantParts : List Int
  momentParts : List (List Int)
  deriving Repr, DecidableEq

/-- The smallest evaluation permitted by the moment interval, divided by
the host mass. The coefficient parts for a common moment are summed first. -/
def OrbitGroup.residual (group : OrbitGroup) : Int :=
  group.constantParts.sum + (group.momentParts.map fun parts => min 0 parts.sum).sum

def OrbitGroup.check (group : OrbitGroup) : Bool :=
  decide (0 < group.residual)

/-- Evaluate moment terms in their listed order. -/
def evaluateMoments : List (List Int) → (Nat → Real) → Real
  | [], _ => 0
  | parts :: rest, moment =>
      (parts.sum : Real) * moment 0 + evaluateMoments rest (fun j => moment (j + 1))

def OrbitGroup.evaluate (group : OrbitGroup) (mass : Real)
    (moment : Nat → Real) : Real :=
  (group.constantParts.sum : Real) * mass + evaluateMoments group.momentParts moment

theorem coefficient_bound (coefficient : Int) {mass moment : Real}
    (hzero : 0 ≤ moment) (hmass : moment ≤ mass) :
    ((min 0 coefficient : Int) : Real) * mass ≤ (coefficient : Real) * moment := by
  by_cases h : 0 ≤ coefficient
  · rw [min_eq_left h, Int.cast_zero, zero_mul]
    have hreal : (0 : Real) ≤ (coefficient : Real) := by exact_mod_cast h
    exact mul_nonneg hreal hzero
  · rw [min_eq_right (le_of_not_ge h)]
    exact mul_le_mul_of_nonpos_left hmass (Int.cast_nonpos.mpr (le_of_not_ge h))

theorem evaluateMoments_bound (parts : List (List Int)) (mass : Real) (moment : Nat → Real)
    (hbox : ∀ j, 0 ≤ moment j ∧ moment j ≤ mass) :
    (((parts.map fun coefficients => min 0 coefficients.sum).sum : Int) : Real) * mass ≤
      evaluateMoments parts moment := by
  induction parts generalizing moment with
  | nil => simp [evaluateMoments]
  | cons head tail ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, evaluateMoments]
    refine add_le_add (coefficient_bound head.sum (hbox 0).1 (hbox 0).2) ?_
    exact ih (fun j => moment (j + 1)) (fun j => hbox (j + 1))

theorem OrbitGroup.evaluate_bound (group : OrbitGroup) (mass : Real) (moment : Nat → Real)
    (hbox : ∀ j, 0 ≤ moment j ∧ moment j ≤ mass) :
    (group.residual : Real) * mass ≤ group.evaluate mass moment := by
  simpa only [OrbitGroup.residual, OrbitGroup.evaluate, Int.cast_add, add_mul] using
    add_le_add (le_refl ((group.constantParts.sum : Real) * mass))
      (evaluateMoments_bound group.momentParts mass moment hbox)

theorem OrbitGroup.mass_le_evaluate (group : OrbitGroup) (mass : Real) (moment : Nat → Real)
    (checked : group.check = true) (hmass : 0 ≤ mass)
    (hbox : ∀ j, 0 ≤ moment j ∧ moment j ≤ mass) :
    mass ≤ group.evaluate mass moment := by
  have positive : 0 < group.residual := of_decide_eq_true checked
  have atLeastOne : (1 : Int) ≤ group.residual := positive
  have castBound : (1 : Real) ≤ (group.residual : Real) := by
    exact_mod_cast atLeastOne
  calc
    mass = 1 * mass := (one_mul mass).symm
    _ ≤ (group.residual : Real) * mass := mul_le_mul_of_nonneg_right castBound hmass
    _ ≤ group.evaluate mass moment := group.evaluate_bound mass moment hbox

def evaluateGroups : List OrbitGroup → (Nat → Real) → (Nat → Nat → Real) → Real
  | [], _, _ => 0
  | group :: rest, mass, moment =>
      group.evaluate (mass 0) (moment 0) +
        evaluateGroups rest (fun i => mass (i + 1)) (fun i => moment (i + 1))

def sumMass : List OrbitGroup → (Nat → Real) → Real
  | [], _ => 0
  | _ :: rest, mass => mass 0 + sumMass rest (fun i => mass (i + 1))

/-- The integer residual checks prove strict positivity whenever the host
masses have positive sum and the listed quantities are their joint moments. -/
theorem evaluateGroups_lower (groups : List OrbitGroup) (mass : Nat → Real)
    (moment : Nat → Nat → Real) (checked : groups.all OrbitGroup.check = true)
    (hmass : ∀ i, 0 ≤ mass i)
    (hbox : ∀ i j, 0 ≤ moment i j ∧ moment i j ≤ mass i) :
    sumMass groups mass ≤ evaluateGroups groups mass moment := by
  induction groups generalizing mass moment with
  | nil => simp [sumMass, evaluateGroups]
  | cons group rest ih =>
    have hc : group.check = true ∧ rest.all OrbitGroup.check = true := by
      simpa only [List.all_cons, Bool.and_eq_true] using checked
    exact add_le_add (group.mass_le_evaluate (mass 0) (moment 0) hc.1 (hmass 0) (hbox 0))
      (ih (fun i => mass (i + 1)) (fun i => moment (i + 1)) hc.2
        (fun i => hmass (i + 1)) (fun i j => hbox (i + 1) j))

def OrbitGroup.checkFloor (floor : Int) (group : OrbitGroup) : Bool :=
  decide (floor ≤ group.residual)

/-- A uniform integer residual lower bound, with the same mass normalization
as the original moment system. -/
theorem evaluateGroups_floor (groups : List OrbitGroup) (mass : Nat → Real)
    (moment : Nat → Nat → Real) (floor : Int)
    (checked : groups.all (OrbitGroup.checkFloor floor) = true)
    (hmass : ∀ i, 0 ≤ mass i)
    (hbox : ∀ i j, 0 ≤ moment i j ∧ moment i j ≤ mass i) :
    (floor : Real) * sumMass groups mass ≤ evaluateGroups groups mass moment := by
  induction groups generalizing mass moment with
  | nil => simp [sumMass, evaluateGroups]
  | cons group rest ih =>
    have hc : group.checkFloor floor = true ∧ rest.all (OrbitGroup.checkFloor floor) = true := by
      simpa only [List.all_cons, Bool.and_eq_true] using checked
    have bound : floor ≤ group.residual := of_decide_eq_true hc.1
    have castBound : (floor : Real) ≤ (group.residual : Real) := by exact_mod_cast bound
    rw [sumMass, mul_add, evaluateGroups]
    exact add_le_add ((mul_le_mul_of_nonneg_right castBound (hmass 0)).trans
      (group.evaluate_bound (mass 0) (moment 0) (hbox 0)))
      (ih (fun i => mass (i + 1)) (fun i => moment (i + 1)) hc.2
        (fun i => hmass (i + 1)) (fun i j => hbox (i + 1) j))

def evaluateResiduals : List Int → (Nat → Real) → Real
  | [], _ => 0
  | head :: tail, mass => (head : Real) * mass 0 + evaluateResiduals tail (fun i => mass (i + 1))

theorem evaluateGroups_residuals (groups : List OrbitGroup) (mass : Nat → Real)
    (moment : Nat → Nat → Real)
    (hbox : ∀ i j, 0 ≤ moment i j ∧ moment i j ≤ mass i) :
    evaluateResiduals (groups.map OrbitGroup.residual) mass ≤
      evaluateGroups groups mass moment := by
  induction groups generalizing mass moment with
  | nil => exact le_rfl
  | cons group rest ih =>
    exact add_le_add (group.evaluate_bound (mass 0) (moment 0) (hbox 0))
      (ih (fun i => mass (i + 1)) (fun i => moment (i + 1)) (fun i j => hbox (i + 1) j))

theorem evaluateResiduals_le (left right : List Int) (mass : Nat → Real)
    (hmass : ∀ i, 0 ≤ mass i)
    (hcoeff : List.Forall₂ (· ≤ ·) left right) :
    evaluateResiduals left mass ≤ evaluateResiduals right mass := by
  induction hcoeff generalizing mass with
  | nil => exact le_rfl
  | cons head tail ih =>
    rw [evaluateResiduals, evaluateResiduals]
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast head) (hmass 0))
      (ih (fun i => mass (i + 1)) (fun i => hmass (i + 1)))

theorem evaluateResiduals_replicate (groups : List OrbitGroup) (mass : Nat → Real)
    (value : Int) :
    evaluateResiduals (List.replicate groups.length value) mass =
      (value : Real) * sumMass groups mass := by
  induction groups generalizing mass with
  | nil => simp [evaluateResiduals, sumMass]
  | cons head tail ih =>
    rw [List.length_cons, List.replicate_succ, evaluateResiduals, sumMass, mul_add, ih]

theorem evaluateResiduals_zipWith (left right : List Int) (hlen : left.length = right.length)
    (mass : Nat → Real) (a b : Int) :
    evaluateResiduals (List.zipWith (fun v w => a * v + b * w) left right) mass =
      (a : Real) * evaluateResiduals left mass + (b : Real) * evaluateResiduals right mass := by
  induction left generalizing right mass with
  | nil =>
    have rightEmpty : right = [] := List.length_eq_zero_iff.mp hlen.symm
    subst right
    simp [evaluateResiduals]
  | cons lhs leftTail ih =>
    cases right with
    | nil => simp at hlen
    | cons rhs rightTail =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zipWith_cons_cons, evaluateResiduals, Int.cast_add, Int.cast_mul]
      rw [ih rightTail hlen (fun i => mass (i + 1))]
      ring

/-- If an independently justified expansion identifies the evaluated integer
combination with the claimed objective plus nonpositive rows, the objective
is strictly positive. This theorem takes the expansion identity as a hypothesis. -/
theorem objective_positive (groups : List OrbitGroup) (mass : Nat → Real)
    (moment : Nat → Nat → Real) (objective slack : Real)
    (checked : groups.all OrbitGroup.check = true) (hmass : ∀ i, 0 ≤ mass i)
    (hbox : ∀ i j, 0 ≤ moment i j ∧ moment i j ≤ mass i)
    (positiveMass : 0 < sumMass groups mass)
    (expansion : evaluateGroups groups mass moment = objective + slack)
    (slackNonpositive : slack ≤ 0) :
    0 < objective := by
  have bounds := evaluateGroups_lower groups mass moment checked hmass hbox
  have totalPositive := lt_of_lt_of_le positiveMass bounds
  rw [expansion] at totalPositive
  exact lt_of_lt_of_le totalPositive (add_le_of_nonpos_right slackNonpositive)

end Jacobson.Certificate

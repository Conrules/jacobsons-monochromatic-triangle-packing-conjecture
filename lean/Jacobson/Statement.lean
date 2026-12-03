import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The finite packing problem and its uniform asymptotic formulation. -/

namespace Jacobson

open Finset
open scoped BigOperators

abbrev Edge (V : Type*) := {e : Finset V // e.card = 2}
abbrev Triangle (V : Type*) := {t : Finset V // t.card = 3}

inductive Color
  | red
  | blue
  deriving DecidableEq, Inhabited

abbrev Coloring (V : Type*) := Edge V → Color

def Incident {V : Type*} (e : Edge V) (t : Triangle V) : Prop :=
  e.val ⊆ t.val

instance incidentDecidable {V : Type*} [DecidableEq V] (e : Edge V) (t : Triangle V) :
    Decidable (Incident e t) :=
  inferInstanceAs (Decidable (e.val ⊆ t.val))

def Monochromatic {V : Type*} (χ : Coloring V) (c : Color) (t : Triangle V) : Prop :=
  ∀ e : Edge V, Incident e t → χ e = c

/-- The family uses one fixed color and no edge belongs to two of its triangles. -/
def IsPacking {V : Type*} (χ : Coloring V) (c : Color) (P : Finset (Triangle V)) : Prop :=
  (∀ t ∈ P, Monochromatic χ c t) ∧
  ∀ ⦃s⦄, s ∈ P → ∀ ⦃t⦄, t ∈ P → ∀ ⦃e : Edge V⦄, Incident e s → Incident e t → s = t

/-- The asymptotic lower bound, with a single threshold working for every coloring. -/
def JacobsonLowerBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ χ : Coloring (Fin n),
    ∃ c : Color, ∃ P : Finset (Triangle (Fin n)),
      IsPacking χ c P ∧ (1 / 20 - ε) * (n : ℝ)^2 ≤ (P.card : ℝ)

/-- Sharpness in the same normalization and for both colors in one coloring. -/
def JacobsonUpperBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ χ : Coloring (Fin n), ∀ c : Color, ∀ P : Finset (Triangle (Fin n)),
      IsPacking χ c P → (P.card : ℝ) ≤ (1 / 20 + ε) * (n : ℝ)^2

/-- Both inequalities in the extremal asymptotic statement in the manuscript. -/
def JacobsonAsymptotic : Prop :=
  JacobsonLowerBound ∧ JacobsonUpperBound

section Weighted

variable {V : Type*} [Fintype V] [DecidableEq V]

def triangleEdges (t : Triangle V) : Finset (Edge V) :=
  univ.filter (fun e => Incident e t)

def edgeTriangles (e : Edge V) : Finset (Triangle V) :=
  univ.filter (Incident e)

@[simp]
theorem mem_triangleEdges {e : Edge V} {t : Triangle V} :
    e ∈ triangleEdges t ↔ Incident e t := by
  simp [triangleEdges]

@[simp]
theorem mem_edgeTriangles {e : Edge V} {t : Triangle V} :
    t ∈ edgeTriangles e ↔ Incident e t := by
  simp [edgeTriangles]

/-- Weights of triangles of other colors are zero. The sum on each edge is at most one. -/
def IsFractionalPacking (χ : Coloring V) (c : Color) (x : Triangle V → ℝ) : Prop :=
  (∀ t, 0 ≤ x t) ∧
  (∀ t, 0 < x t → Monochromatic χ c t) ∧
  ∀ e, (∑ t ∈ edgeTriangles e, x t) ≤ 1

def packingMass (x : Triangle V → ℝ) : ℝ :=
  ∑ t, x t

/-- A cover for one fixed color. Weights on the other color are zero. -/
def IsFractionalCover (χ : Coloring V) (c : Color) (w : Edge V → ℝ) : Prop :=
  (∀ e, 0 ≤ w e) ∧
  (∀ e, χ e ≠ c → w e = 0) ∧
  ∀ t, Monochromatic χ c t → 1 ≤ ∑ e ∈ triangleEdges t, w e

def coverMass (w : Edge V → ℝ) : ℝ :=
  ∑ e, w e

/-- The fractional counterpart with exactly the same uniform quantifiers. -/
def FractionalJacobsonLowerBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ χ : Coloring (Fin n),
    ∃ c : Color, ∃ x : Triangle (Fin n) → ℝ,
      IsFractionalPacking χ c x ∧ (1 / 20 - ε) * (n : ℝ)^2 ≤ packingMass x

/-- The uniform, fixed-triangle specialization of the rounding theorem used in the paper. -/
def UniformTriangleRounding : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ χ : Coloring (Fin n),
    ∀ c : Color, ∀ x : Triangle (Fin n) → ℝ, IsFractionalPacking χ c x →
      ∃ P : Finset (Triangle (Fin n)), IsPacking χ c P ∧
        packingMass x - ε * (n : ℝ)^2 ≤ (P.card : ℝ)

end Weighted

end Jacobson

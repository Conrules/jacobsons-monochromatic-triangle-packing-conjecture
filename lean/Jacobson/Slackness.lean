import Jacobson.Fractional
import Mathlib.Tactic.Ring

/-! The exact finite gap identity and complementary slackness. -/

namespace Jacobson

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def edgeLoad (x : Triangle V → ℝ) (e : Edge V) : ℝ :=
  ∑ t ∈ edgeTriangles e, x t

def triangleWeight (w : Edge V → ℝ) (t : Triangle V) : ℝ :=
  ∑ e ∈ triangleEdges t, w e

theorem weighted_incidence_swap (x : Triangle V → ℝ) (w : Edge V → ℝ) :
    (∑ t, x t * triangleWeight w t) = ∑ e, w e * edgeLoad x e := by
  calc
    (∑ t, x t * triangleWeight w t) =
        ∑ t, ∑ e, if Incident e t then x t * w e else 0 := by
      refine sum_congr rfl fun t _ => ?_
      simp [triangleWeight, triangleEdges, mul_sum, sum_filter]
    _ = ∑ e, ∑ t, if Incident e t then w e * x t else 0 := by
      rw [sum_comm]
      simp only [mul_comm]
    _ = _ := by
      refine sum_congr rfl fun e _ => ?_
      simp [edgeLoad, edgeTriangles, mul_sum, sum_filter]

theorem gap_eq_edgeSlack_add_triangleSlack (x : Triangle V → ℝ) (w : Edge V → ℝ) :
    coverMass w - packingMass x =
      (∑ e, w e * (1 - edgeLoad x e)) +
      ∑ t, x t * (triangleWeight w t - 1) := by
  simp_rw [mul_sub, mul_one, sum_sub_distrib]
  rw [weighted_incidence_swap]
  unfold coverMass packingMass
  ring

theorem cover_slacks_nonneg {χ : Coloring V} {c : Color}
    {x : Triangle V → ℝ} {w : Edge V → ℝ}
    (hx : IsFractionalPacking χ c x) (hw : IsFractionalCover χ c w) :
    (∀ e, 0 ≤ w e * (1 - edgeLoad x e)) ∧
    (∀ t, 0 ≤ x t * (triangleWeight w t - 1)) := by
  refine ⟨fun e => mul_nonneg (hw.1 e) (sub_nonneg.mpr (hx.2.2 e)), fun t => ?_⟩
  rcases (hx.1 t).eq_or_lt with h | h
  · simp [← h]
  · exact mul_nonneg (hx.1 t) (sub_nonneg.mpr (hw.2.2 t (hx.2.1 t h)))

theorem complementary_slackness {χ : Coloring V} {c : Color}
    {x : Triangle V → ℝ} {w : Edge V → ℝ}
    (hx : IsFractionalPacking χ c x) (hw : IsFractionalCover χ c w)
    (heq : coverMass w = packingMass x) :
    (∀ e, 0 < w e → edgeLoad x e = 1) ∧
    (∀ t, 0 < x t → triangleWeight w t = 1) := by
  obtain ⟨hnE, hnT⟩ := cover_slacks_nonneg hx hw
  have hsum := gap_eq_edgeSlack_add_triangleSlack x w
  rw [heq, sub_self] at hsum
  have hE : (∑ e, w e * (1 - edgeLoad x e)) = 0 := by
    have hsE := sum_nonneg (fun e (_ : e ∈ univ) => hnE e)
    have hsT := sum_nonneg (fun t (_ : t ∈ univ) => hnT t)
    linarith
  have hT : (∑ t, x t * (triangleWeight w t - 1)) = 0 := by linarith
  constructor
  · intro e he
    have hze := (sum_eq_zero_iff_of_nonneg (fun f _ => hnE f)).mp hE e (mem_univ e)
    have hs := (mul_eq_zero.mp hze).resolve_left he.ne'
    linarith
  · intro t ht
    have hzt := (sum_eq_zero_iff_of_nonneg (fun s _ => hnT s)).mp hT t (mem_univ t)
    have hs := (mul_eq_zero.mp hzt).resolve_left ht.ne'
    linarith

/-- The tight edge marginal identity at a finite optimum. The function may be
discontinuous at zero or elsewhere, so this also handles endpoint indicators. -/
theorem tight_edge_moment_at_optimum {χ : Coloring V} {c : Color}
    {x : Triangle V → ℝ} {w : Edge V → ℝ}
    (hx : IsFractionalPacking χ c x) (hw : IsFractionalCover χ c w)
    (heq : coverMass w = packingMass x) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ e, f (w e)) = ∑ t, x t * ∑ e ∈ triangleEdges t, f (w e) := by
  change (∑ e, f (w e)) = ∑ t, x t * triangleWeight (fun e => f (w e)) t
  rw [weighted_incidence_swap]
  refine sum_congr rfl fun e _ => ?_
  rcases (hw.1 e).eq_or_lt with h | h
  · simp [← h, hf]
  · simp [(complementary_slackness hx hw heq).1 e h]

end Jacobson


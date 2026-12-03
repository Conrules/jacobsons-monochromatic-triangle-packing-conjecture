import Jacobson.Statement
import Mathlib.Tactic.Linarith

/-! Weak duality and the transfer from a uniform rounding theorem. -/

namespace Jacobson

open Finset
open scoped BigOperators

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {χ : Coloring V} {c : Color}

theorem packingMass_le_coverMass {x : Triangle V → ℝ} {w : Edge V → ℝ}
    (hx : IsFractionalPacking χ c x) (hw : IsFractionalCover χ c w) :
    packingMass x ≤ coverMass w := by
  calc
    packingMass x ≤ ∑ t : Triangle V, x t * ∑ e ∈ triangleEdges t, w e := by
      refine sum_le_sum fun t _ => ?_
      by_cases hp : 0 < x t
      · simpa using mul_le_mul_of_nonneg_left (hw.2.2 t (hx.2.1 t hp)) (hx.1 t)
      · have : x t = 0 := le_antisymm (le_of_not_gt hp) (hx.1 t)
        simp [this]
    _ = ∑ t : Triangle V, ∑ e : Edge V, if Incident e t then x t * w e else 0 := by
      apply sum_congr rfl
      intro t _
      rw [mul_sum]
      simp [triangleEdges, sum_filter]
    _ = ∑ e : Edge V, ∑ t : Triangle V, if Incident e t then x t * w e else 0 :=
      sum_comm
    _ = ∑ e : Edge V, (∑ t ∈ edgeTriangles e, x t) * w e := by
      apply sum_congr rfl
      intro e _
      rw [sum_mul]
      simp [edgeTriangles, sum_filter]
    _ ≤ coverMass w := by
      refine sum_le_sum fun e _ => ?_
      simpa using mul_le_mul_of_nonneg_right (hx.2.2 e) (hw.1 e)

noncomputable def integralWeights (P : Finset (Triangle V)) (t : Triangle V) : ℝ :=
  if t ∈ P then 1 else 0

theorem integralWeights_mass (P : Finset (Triangle V)) :
    packingMass (integralWeights P) = (P.card : ℝ) := by
  classical
  simp [packingMass, integralWeights]

theorem IsPacking.fractional {P : Finset (Triangle V)} (hP : IsPacking χ c P) :
    IsFractionalPacking χ c (integralWeights P) := by
  classical
  refine ⟨fun t => by simp [integralWeights]; split <;> simp,
    fun t ht => ?_, fun e => ?_⟩
  · by_cases hm : t ∈ P
    · exact hP.1 t hm
    · simp [integralWeights, hm] at ht
  · have hcard : ((edgeTriangles e).filter (· ∈ P)).card ≤ 1 := by
      rw [card_le_one]
      intro s hs t ht
      simp only [mem_filter, mem_edgeTriangles] at hs ht
      exact hP.2 hs.2 ht.2 hs.1 ht.1
    have heq : (∑ t ∈ edgeTriangles e, integralWeights P t)
        = (((edgeTriangles e).filter (· ∈ P)).card : ℝ) := by
      unfold integralWeights
      rw [← sum_filter]
      simp
    rw [heq]
    exact_mod_cast hcard

end Finite

theorem fractionalLower_of_integralLower (h : JacobsonLowerBound) :
    FractionalJacobsonLowerBound := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, ?_⟩
  intro n hn χ
  obtain ⟨c, P, hP, hbound⟩ := hN n hn χ
  exact ⟨c, integralWeights P, hP.fractional,
    by simpa only [integralWeights_mass] using hbound⟩

/-- The manuscript invokes `rounding` as an external uniform asymptotic theorem. -/
theorem integralLower_of_fractionalLower (rounding : UniformTriangleRounding)
    (bound : FractionalJacobsonLowerBound) : JacobsonLowerBound := by
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith
  obtain ⟨N₁, hN₁⟩ := bound (ε / 2) hhalf
  obtain ⟨N₂, hN₂⟩ := rounding (ε / 2) hhalf
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn χ
  obtain ⟨c, x, hx, hmass⟩ := hN₁ n ((le_max_left _ _).trans hn) χ
  obtain ⟨P, hP, hround⟩ := hN₂ n ((le_max_right _ _).trans hn) χ c x hx
  exact ⟨c, P, hP, by linarith only [hround, hmass]⟩

theorem integralLower_iff_fractionalLower (rounding : UniformTriangleRounding) :
    JacobsonLowerBound ↔ FractionalJacobsonLowerBound :=
  ⟨fractionalLower_of_integralLower, integralLower_of_fractionalLower rounding⟩

end Jacobson

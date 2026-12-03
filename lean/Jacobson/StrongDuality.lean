import Jacobson.Fractional
import Jacobson.LinearPacking

/-! Real-valued triangle packing and covering are attained dual linear programs. -/

namespace Jacobson

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem triangle_has_edge (t : Triangle V) : ∃ e : Edge V, Incident e t := by
  have hc : 2 ≤ t.val.card := by rw [t.property]; decide
  obtain ⟨e, he, hcard⟩ := exists_subset_card_eq hc
  exact ⟨⟨e, hcard⟩, he⟩

/-- Truncating a nonnegative cover at one preserves feasibility. -/
theorem IsFractionalCover.truncate {χ : Coloring V} {c : Color} {w : Edge V → ℝ}
    (hw : IsFractionalCover χ c w) :
    IsFractionalCover χ c (fun e => min (w e) 1) := by
  refine ⟨fun e => le_min (hw.1 e) zero_le_one,
    fun e he => by simp [hw.2.1 e he], ?_⟩
  intro t ht
  by_cases hall : ∀ e ∈ triangleEdges t, w e ≤ 1
  · convert hw.2.2 t ht using 1
    exact sum_congr rfl fun e he => min_eq_left (hall e he)
  · push_neg at hall
    obtain ⟨e, he, hgt⟩ := hall
    calc
      1 = min (w e) 1 := (min_eq_right hgt.le).symm
      _ ≤ _ := single_le_sum (fun f _ => le_min (hw.1 f) zero_le_one) he

instance monochromaticDecidable (χ : Coloring V) (c : Color) (t : Triangle V) :
    Decidable (Monochromatic χ c t) := by
  unfold Monochromatic
  infer_instance

private def incidenceCoefficient (e : Edge V) (t : Triangle V) : ℝ :=
  if Incident e t then 1 else 0

omit [Fintype V] in
private theorem incidence_nonneg (e : Edge V) (t : Triangle V) :
    0 ≤ incidenceCoefficient e t := by
  unfold incidenceCoefficient
  split <;> norm_num

private noncomputable def expandMono (χ : Coloring V) (c : Color)
    (x : {t : Triangle V // Monochromatic χ c t} → ℝ) (t : Triangle V) : ℝ :=
  if ht : Monochromatic χ c t then x ⟨t, ht⟩ else 0

private theorem sum_expandMono (χ : Coloring V) (c : Color)
    (x : {t : Triangle V // Monochromatic χ c t} → ℝ) (g : Triangle V → ℝ) :
    (∑ t : Triangle V, g t * expandMono χ c x t) =
      ∑ t : {t : Triangle V // Monochromatic χ c t}, g t.val * x t := by
  classical
  calc
    (∑ t : Triangle V, g t * expandMono χ c x t) =
        ∑ t ∈ univ.filter (Monochromatic χ c), g t * expandMono χ c x t := by
      rw [sum_filter]
      refine sum_congr rfl fun t _ => ?_
      by_cases ht : Monochromatic χ c t <;> simp [expandMono, ht]
    _ = _ := sum_bij (fun t ht => ⟨t, (mem_filter.mp ht).2⟩)
      (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun t _ => ⟨t.val, mem_filter.mpr ⟨mem_univ _, t.property⟩, Subtype.ext rfl⟩)
      (fun t ht => by simp [expandMono, (mem_filter.mp ht).2])

private theorem dual_weights_cover (χ : Coloring V) (c : Color) {y : Edge V → ℝ}
    (hy : LinearPacking.DualFeasible
      (fun e (t : {t : Triangle V // Monochromatic χ c t}) => incidenceCoefficient e t.val) y) :
    IsFractionalCover χ c (fun e => if χ e = c then y e else 0) := by
  refine ⟨fun e => by by_cases he : χ e = c <;> simp [he, hy.1 e],
    fun e h => if_neg h, ?_⟩
  intro t ht
  have hload := hy.2 ⟨t, ht⟩
  simp only [incidenceCoefficient, ite_mul, one_mul, zero_mul, ← sum_filter] at hload
  refine hload.trans_eq ?_
  apply sum_congr rfl
  intro e he
  exact (if_pos (ht e (mem_triangleEdges.mp he))).symm

private theorem expanded_weights_pack (χ : Coloring V) (c : Color)
    {x : {t : Triangle V // Monochromatic χ c t} → ℝ}
    (hx : LinearPacking.Feasible
      (fun e (t : {t : Triangle V // Monochromatic χ c t}) => incidenceCoefficient e t.val) x) :
    IsFractionalPacking χ c (expandMono χ c x) := by
  refine ⟨fun t => ?_, fun t h => ?_, fun e => ?_⟩
  · unfold expandMono
    split
    · exact hx.1 _
    · exact le_rfl
  · by_contra ht
    simp [expandMono, ht] at h
  · calc
      (∑ t ∈ edgeTriangles e, expandMono χ c x t) =
          ∑ t : Triangle V, incidenceCoefficient e t * expandMono χ c x t := by
        simp [edgeTriangles, sum_filter, incidenceCoefficient, ite_mul]
      _ = _ := sum_expandMono χ c x (incidenceCoefficient e)
      _ ≤ 1 := hx.2 e

/-- Finite primal and dual optima, in precisely the same color graph.
The cover is attained with weights in the closed unit interval. -/
theorem exists_optimal_packing_cover (χ : Coloring V) (c : Color) :
    ∃ x : Triangle V → ℝ, ∃ w : Edge V → ℝ,
      IsFractionalPacking χ c x ∧ IsFractionalCover χ c w ∧
      packingMass x = coverMass w ∧ ∀ e, w e ≤ 1 := by
  classical
  let A (e : Edge V) (t : {t : Triangle V // Monochromatic χ c t}) :=
    incidenceCoefficient e t.val
  obtain ⟨x, hx, hm⟩ := LinearPacking.exists_primal_maximum A
    (fun e t => incidence_nonneg e t.val) (fun t => by
      obtain ⟨e, he⟩ := triangle_has_edge t.val
      exact ⟨e, by simp [A, incidenceCoefficient, he]⟩)
  obtain ⟨y, hy, hcost⟩ :=
    LinearPacking.exists_dual_of_upper_bound A (LinearPacking.total x) hm
  let z (e : Edge V) := if χ e = c then y e else 0
  let w (e : Edge V) := min (z e) 1
  have hzw : IsFractionalCover χ c z := dual_weights_cover χ c hy
  have hw : IsFractionalCover χ c w := hzw.truncate
  have hpack := expanded_weights_pack χ c hx
  have hmp : packingMass (expandMono χ c x) = LinearPacking.total x := by
    simpa only [one_mul, packingMass, LinearPacking.total] using
      sum_expandMono χ c x (fun _ => 1)
  have hmw : coverMass w ≤ packingMass (expandMono χ c x) := by
    rw [hmp]
    refine le_trans ?_ hcost
    exact sum_le_sum fun e _ => (min_le_left _ _).trans (by
      dsimp [z]
      split <;> first | exact le_rfl | exact hy.1 e)
  exact ⟨expandMono χ c x, w, hpack, hw,
    (packingMass_le_coverMass hpack hw).antisymm hmw, fun e => min_le_right _ _⟩

/-- Direct formulation by exclusion of two cheap covers on one common coloring. -/
def CoverJacobsonLowerBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ χ : Coloring (Fin n),
    ∀ r b : Edge (Fin n) → ℝ,
      IsFractionalCover χ .red r → IsFractionalCover χ .blue b →
      (1 / 20 - ε) * (n : ℝ)^2 ≤ coverMass r ∨
      (1 / 20 - ε) * (n : ℝ)^2 ≤ coverMass b

theorem coverJacobsonLower_iff_fractional :
    CoverJacobsonLowerBound ↔ FractionalJacobsonLowerBound := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn χ => ?_⟩
    obtain ⟨xR, wR, hxR, hwR, heR, _⟩ := exists_optimal_packing_cover χ .red
    obtain ⟨xB, wB, hxB, hwB, heB, _⟩ := exists_optimal_packing_cover χ .blue
    rcases hN n hn χ wR wB hwR hwB with hr | hb
    · exact ⟨.red, xR, hxR, heR ▸ hr⟩
    · exact ⟨.blue, xB, hxB, heB ▸ hb⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn χ r b hr hb => ?_⟩
    obtain ⟨c, x, hx, hm⟩ := hN n hn χ
    cases c with
    | red => exact Or.inl (hm.trans (packingMass_le_coverMass hx hr))
    | blue => exact Or.inr (hm.trans (packingMass_le_coverMass hx hb))

end Jacobson



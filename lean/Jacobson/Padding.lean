import Jacobson.StrongDuality
import Mathlib.Tactic.Ring

/-! Fill the two cover costs independently on a fixed coloring. -/

namespace Jacobson

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def colorUnitCover (χ : Coloring V) (c : Color) (e : Edge V) : ℝ :=
  if χ e = c then 1 else 0

noncomputable def paddedCover (χ : Coloring V) (c : Color)
    (w : Edge V → ℝ) (s : ℝ) (e : Edge V) : ℝ :=
  w e + s * (colorUnitCover χ c e - w e)

private theorem cover_le_colorUnit {χ : Coloring V} {c : Color} {w : Edge V → ℝ}
    (hw : IsFractionalCover χ c w) (hc : ∀ e, w e ≤ 1) (e : Edge V) :
    w e ≤ colorUnitCover χ c e := by
  by_cases he : χ e = c
  · simpa [colorUnitCover, he] using hc e
  · simp [colorUnitCover, he, hw.2.1 e he]

theorem padded_cover_feasible {χ : Coloring V} {c : Color} {w : Edge V → ℝ}
    {s : ℝ} (hw : IsFractionalCover χ c w) (hc : ∀ e, w e ≤ 1) (hs : 0 ≤ s) :
    IsFractionalCover χ c (paddedCover χ c w s) := by
  have hmono (e : Edge V) : w e ≤ paddedCover χ c w s e :=
    le_add_of_nonneg_right (mul_nonneg hs (sub_nonneg.mpr (cover_le_colorUnit hw hc e)))
  refine ⟨fun e => (hw.1 e).trans (hmono e), ?_, fun t ht => ?_⟩
  · intro e hne
    simp [paddedCover, colorUnitCover, hne, hw.2.1 e hne]
  · exact (hw.2.2 t ht).trans (sum_le_sum (fun e _ => hmono e))

omit [DecidableEq V] in
theorem paddedCover_mass (χ : Coloring V) (c : Color) (w : Edge V → ℝ) (s : ℝ) :
    coverMass (paddedCover χ c w s) =
      coverMass w + s * (coverMass (colorUnitCover χ c) - coverMass w) := by
  simp [coverMass, paddedCover, sum_add_distrib, ← mul_sum, sum_sub_distrib]

theorem exists_padding_to_cost {χ : Coloring V} {c : Color} {w : Edge V → ℝ} {target : ℝ}
    (hw : IsFractionalCover χ c w) (hc : ∀ e, w e ≤ 1)
    (hlo : coverMass w ≤ target) (hhi : target ≤ coverMass (colorUnitCover χ c)) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      IsFractionalCover χ c (paddedCover χ c w s) ∧
      (∀ e, w e ≤ paddedCover χ c w s e ∧ paddedCover χ c w s e ≤ 1) ∧
      coverMass (paddedCover χ c w s) = target := by
  let cap := coverMass (colorUnitCover χ c)
  let cs := coverMass w
  have hcs : cs ≤ cap := hlo.trans hhi
  obtain ⟨s, hs₀, hs₁, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ cs + s * (cap - cs) = target := by
    rcases hcs.eq_or_lt with h | h
    · have ht : target = cs := le_antisymm (hhi.trans h.ge) hlo
      exact ⟨0, le_rfl, zero_le_one, by simp [ht]⟩
    · have hpos : 0 < cap - cs := sub_pos.mpr h
      refine ⟨(target - cs) / (cap - cs), div_nonneg (sub_nonneg.mpr hlo) hpos.le, ?_, ?_⟩
      · rw [div_le_iff₀ hpos, one_mul]
        exact sub_le_sub_right hhi _
      · rw [div_mul_cancel₀ _ hpos.ne']
        ring
  refine ⟨s, hs₀, hs₁, padded_cover_feasible hw hc hs₀, fun e => ?_, ?_⟩
  · have he := cover_le_colorUnit hw hc e
    have hunit : colorUnitCover χ c e ≤ 1 := by
      unfold colorUnitCover
      split <;> norm_num
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg hs₀ (sub_nonneg.mpr he))
    · calc
        paddedCover χ c w s e ≤ w e + 1 * (colorUnitCover χ c e - w e) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hs₁ (sub_nonneg.mpr he))
        _ = colorUnitCover χ c e := by ring
        _ ≤ 1 := hunit
  · rw [paddedCover_mass]
    exact hs

/-- The pointwise variance comparison used after padding. -/
theorem variance_before_le_variance_after_add_increment
    {w z : ℝ} (h : w ≤ z) (hz : z ≤ 1) :
    w * (1 - w) - z * (1 - z) ≤ z - w := by
  have hm := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2 - w - z by linarith)
  nlinarith

end Jacobson



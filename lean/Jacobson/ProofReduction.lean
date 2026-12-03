import Jacobson.StrongDuality
import Jacobson.UpperBound
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Exact entry and exit points for the lower-bound proof. -/

namespace Jacobson

open Filter

/-- Both cover witnesses use one coloring of the complete graph. -/
structure TwoCovers (n : ℕ) where
  coloring : Coloring (Fin n)
  red : Edge (Fin n) → ℝ
  blue : Edge (Fin n) → ℝ
  red_cover : IsFractionalCover coloring .red red
  blue_cover : IsFractionalCover coloring .blue blue
  red_capped : ∀ e, red e ≤ 1
  blue_capped : ∀ e, blue e ≤ 1

def TwoCovers.Cheap {n : ℕ} (C : TwoCovers n) (ε : ℝ) : Prop :=
  coverMass C.red < (1 / 20 - ε) * (n : ℝ)^2 ∧
  coverMass C.blue < (1 / 20 - ε) * (n : ℝ)^2

/-- Failure of the cover lower bound gives capped counterexamples of arbitrarily
large order, all with a common positive gap. -/
theorem not_cover_lower_iff :
    ¬ CoverJacobsonLowerBound ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ C : TwoCovers n, C.Cheap ε := by
  classical
  constructor
  · intro h
    unfold CoverJacobsonLowerBound at h
    push Not at h
    obtain ⟨ε, hε, hbig⟩ := h
    refine ⟨ε, hε, fun N => ?_⟩
    obtain ⟨n, hn, χ, red, blue, hR, hB, hr, hb⟩ := hbig N
    let t (w : Edge (Fin n) → ℝ) (e : Edge (Fin n)) := min (w e) 1
    have hmass (w : Edge (Fin n) → ℝ) : coverMass (t w) ≤ coverMass w :=
      Finset.sum_le_sum fun _ _ => min_le_left _ _
    let C : TwoCovers n :=
      ⟨χ, t red, t blue, hR.truncate, hB.truncate,
        fun _ => min_le_right _ _, fun _ => min_le_right _ _⟩
    exact ⟨n, hn, C, (hmass red).trans_lt hr, (hmass blue).trans_lt hb⟩
  · rintro ⟨ε, hε, hex⟩ h
    obtain ⟨N, hN⟩ := h ε hε
    obtain ⟨n, hn, C, hc⟩ := hex N
    rcases hN n hn C.coloring C.red C.blue C.red_cover C.blue_cover with hR | hB
    · exact hc.1.not_ge hR
    · exact hc.2.not_ge hB

theorem counterexample_sequence (h : ¬ CoverJacobsonLowerBound) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ sizes : ℕ → ℕ, Tendsto sizes atTop atTop ∧
      ∃ seq : ∀ i, TwoCovers (sizes i), ∀ i, (seq i).Cheap ε := by
  classical
  obtain ⟨ε, hε, hC⟩ := not_cover_lower_iff.mp h
  choose sizes hsize C hcheap using hC
  refine ⟨ε, hε, sizes, ?_, C, hcheap⟩
  exact tendsto_atTop_atTop.mpr fun k => ⟨k, fun i hi => hi.trans (hsize i)⟩

/-- Once both structural branches have been established, the excluded
intervals overlap by the stated strict rational amount. -/
theorem price_branches_overlap {h : ℝ} (hLow : (2491 : ℝ) / 5000 < h)
    (hHigh : h < (12500 : ℝ) / 25091) : False := by
  have hgap : ((12500 : ℝ) / 25091) ≤ (2491 : ℝ) / 5000 := by norm_num
  exact hLow.not_ge (hHigh.le.trans hgap)

/-- The final transfer requires both the cover lower bound and uniform
triangle rounding. Its upper-bound half is proved unconditionally. -/
theorem jacobson_asymptotic_of_cover_lower_and_rounding
    (coverLower : CoverJacobsonLowerBound) (rounding : UniformTriangleRounding) :
    JacobsonAsymptotic :=
  ⟨integralLower_of_fractionalLower rounding (coverJacobsonLower_iff_fractional.mp coverLower),
    jacobson_upper_bound⟩

end Jacobson

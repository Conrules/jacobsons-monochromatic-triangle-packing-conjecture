import Mathlib.Tactic

namespace Jacobson.Pentagon

/-- The root-replacement identity, with all six nonnegative defects exposed. -/
theorem corrected_defect_identity
    (z₀ z₁ z₂ O P₁ P₂ r u u₀ κ : ℝ) :
    let S := z₀ + z₁ + z₂ + O
    let R := z₁ + z₂ + O
    let v := R - r + 10 * (u - u₀) + κ
    let e := S - 1 + 5 * (u - u₀) + κ / 2
    let s₁ := z₀ + z₁ + P₁ - 1
    let s₂ := z₀ + z₂ + P₂ - 1
    2 * e = v + (r - (P₁ + P₂)) + O + s₁ + s₂ := by
  dsimp
  ring

theorem corrected_defects_nonnegative
    (e v P O s₁ s₂ : ℝ)
    (hid : 2 * e = v + P + O + s₁ + s₂)
    (hv : 0 ≤ v) (hP : 0 ≤ P) (hO : 0 ≤ O)
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    0 ≤ e ∧ v ≤ 2 * e ∧ O ≤ 2 * e := by
  constructor
  · linarith
  constructor <;> linarith

/-- Algebra in the second replacement, before integrating over the first point. -/
theorem second_replacement_budget
    (Q b W W₀ d M M' v ε c₁ : ℝ)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hv : 0 ≤ v)
    (hM : M' ≤ M + ε + b)
    (hW : W ≤ W₀ + 20 * d + v)
    (hd : 0 ≤ d)
    (hbudget : Q + (1 - W - 5 * d) * b ≤ 5 * d * M' + v / 2)
    (hc : c₁ = 1 - W₀ - 30 * d) :
    Q + c₁ * b ≤ 5 * d * M + 5 * d * ε + 3 * v / 2 := by
  have h₁ : d * M' ≤ d * (M + ε + b) :=
    mul_le_mul_of_nonneg_left hM hd
  have h₂ : W * b ≤ (W₀ + 20 * d + v) * b :=
    mul_le_mul_of_nonneg_right hW hb
  have h₃ : v * b ≤ v := by nlinarith
  nlinarith

/-- Summing conditional second-replacement budgets retains the original
bad-point charge. -/
theorem integrated_replacement_budget
    (I ε Q c d b : ℝ)
    (hI : I ≤ ε + 5 * d * b + 3 * Q)
    (hQ : Q + c * b ≤ ε) :
    I ≤ 4 * ε - (3 * c - 5 * d) * b := by linarith

/-- The final reassignment of bad points absorbs its own extra wrong edges. -/
theorem reassignment_wrong_bound
    (ε c c₁ d b : ℝ)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hc₁ : 0 < c₁)
    (hcharge : c₁ ≤ 3 * c - 5 * d) :
    (4 * ε - (3 * c - 5 * d) * b) / (2 * c₁) +
        (2 / 5 : ℝ) * b * (1 - b) + b ^ 2 / 2 ≤ 2 * ε / c₁ := by
  apply (mul_le_mul_iff_left₀ (show 0 < 2 * c₁ by positivity)).mp
  field_simp
  nlinarith [mul_nonneg hb (sub_nonneg.mpr hb1),
    mul_nonneg hb (sub_nonneg.mpr hcharge)]

end Jacobson.Pentagon

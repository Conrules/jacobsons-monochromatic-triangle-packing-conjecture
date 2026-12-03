import Jacobson.PentagonBadGain
import Mathlib.Tactic

namespace Jacobson.Pentagon.BadModel
open scoped BigOperators
noncomputable section

variable (P : Fin 5 → Type*) [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
  [∀ i, Nonempty (P i)]
variable (B : Type*) [Fintype B] [DecidableEq B]
variable (χ : Coloring (Vertex P B))

def rawMismatch (bad : B) (r : Fin 5) : ℝ :=
  ∑ j, ∑ a : P j, if j = r then (0 : ℝ) else
    if attachmentBits P B χ bad j a = red r j then 0 else 1

theorem rawMismatch_weighted_lower (A : ℝ) (hA : 0 < A)
    (hmax : ∀ i, (Fintype.card (P i) : ℝ) ≤ A) (bad : B) (r : Fin 5) :
    rawMismatch P B χ bad r/A ≤
      ∑ j, ∑ a : P j, FiniteSampling.uniformCoordinate P j a*
        (if j = r then (0 : ℝ) else if attachmentBits P B χ bad j a = red r j then 0 else 1) := by
  have hweight (j : Fin 5) (a : P j) : 1/A ≤ FiniteSampling.uniformCoordinate P j a := by
    apply div_le_div_of_nonneg_left (by norm_num)
      (show (0 : ℝ) < (Fintype.card (P j) : ℝ) by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (P j)))
      (hmax j)
  calc
    _ = (1/A)*(∑ j, ∑ a : P j, if j = r then (0 : ℝ) else
        if attachmentBits P B χ bad j a = red r j then 0 else 1) := by unfold rawMismatch; ring
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_right (hweight j a)
      split_ifs <;> norm_num

theorem badTotal_lower_of_raw_distance (s A d : ℝ) (hs : 0 < s) (hA : 0 < A)
    (hmin : ∀ i, s ≤ (Fintype.card (P i) : ℝ))
    (hmax : ∀ i, (Fintype.card (P i) : ℝ) ≤ A)
    (hbad : ∀ bad : B, ∀ r : Fin 5, d*A ≤ rawMismatch P B χ bad r) :
    (Fintype.card B : ℝ)*s*(1+(3/10)*d-totalWrongCount P B χ/s^2) ≤
      badTotal P B χ s .red+badTotal P B χ s .blue := by
  apply badTotal_lower P B χ s d hs hmin
  intro bad r
  exact ((le_div_iff₀ hA).2 (hbad bad r)).trans
    (rawMismatch_weighted_lower P B χ A hA hmax bad r)

end
end Jacobson.Pentagon.BadModel

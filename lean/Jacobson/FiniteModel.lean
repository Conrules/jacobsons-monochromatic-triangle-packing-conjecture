import Jacobson.Statement
import Jacobson.Variation
import Jacobson.FlagSampling
import Mathlib.Data.Fintype.Sum

/-! Weighted finite vertex models, with an explicit feasibility-preserving
augmentation for the equal-fee argument. The diagonal is part of the model. -/

namespace Jacobson

open Finset
open scoped BigOperators

structure FiniteModel (V : Type*) [Fintype V] where
  vertexMass : V → ℝ
  vertexMass_nonneg : ∀ x, 0 ≤ vertexMass x
  vertexMass_total : ∑ x, vertexMass x = 1
  color : V → V → Color
  color_symm : ∀ x y, color x y = color y x
  weight : V → V → ℝ
  weight_symm : ∀ x y, weight x y = weight y x
  weight_nonneg : ∀ x y, 0 ≤ weight x y
  weight_le_one : ∀ x y, weight x y ≤ 1
  covers : ∀ x y z,
    color x y = color x z → color x y = color y z →
    1 ≤ weight x y + weight x z + weight y z

namespace FiniteModel

variable {V : Type*} [Fintype V]

noncomputable def colorWeight (M : FiniteModel V) (c : Color) (x y : V) : ℝ :=
  if M.color x y = c then M.weight x y else 0

theorem colorWeight_symm (M : FiniteModel V) (c : Color) (x y : V) :
    M.colorWeight c x y = M.colorWeight c y x := by
  simp [colorWeight, M.color_symm x y, M.weight_symm x y]

theorem colorWeight_nonneg (M : FiniteModel V) (c : Color) (x y : V) :
    0 ≤ M.colorWeight c x y := by
  unfold colorWeight
  split <;> simp [M.weight_nonneg]

noncomputable def rowFee (M : FiniteModel V) (c : Color) (x : V) : ℝ :=
  FlagSampling.expect M.vertexMass (M.colorWeight c x)

noncomputable def fee (M : FiniteModel V) (c : Color) : ℝ :=
  FlagSampling.expect M.vertexMass (M.rowFee c)

noncomputable def bothFees (M : FiniteModel V) : Variation.Fee := (M.fee .red, M.fee .blue)

theorem fee_nonneg (M : FiniteModel V) (c : Color) : 0 ≤ M.fee c :=
  FlagSampling.expect_nonneg M.vertexMass_nonneg
    (fun x => FlagSampling.expect_nonneg M.vertexMass_nonneg (M.colorWeight_nonneg c x))

private noncomputable def augmentMass (M : FiniteModel V) (s : ℝ) : V ⊕ Unit → ℝ
  | .inl x => (1 - s) * M.vertexMass x
  | .inr _ => s

private def augmentColor (M : FiniteModel V) (added : Color) : V ⊕ Unit → V ⊕ Unit → Color
  | .inl x, .inl y => M.color x y
  | _, _ => added

private noncomputable def augmentWeight (M : FiniteModel V) : V ⊕ Unit → V ⊕ Unit → ℝ
  | .inl x, .inl y => M.weight x y
  | .inr _, .inr _ => 1 / 3
  | _, _ => 1 / 2

/-- Add an atom of the specified color with old-new weights 1/2 and
new-new weight 1/3. Every triangle, including a repeated tuple, stays covered. -/
noncomputable def augment (M : FiniteModel V) (added : Color) (s : ℝ)
    (h₀ : 0 ≤ s) (h₁ : s ≤ 1) : FiniteModel (V ⊕ Unit) where
  vertexMass := augmentMass M s
  vertexMass_nonneg x := by
    cases x with
    | inl x => exact mul_nonneg (sub_nonneg.mpr h₁) (M.vertexMass_nonneg x)
    | inr _ => exact h₀
  vertexMass_total := by
    rw [Fintype.sum_sum_type]
    simp [augmentMass, ← mul_sum, M.vertexMass_total]
  color := augmentColor M added
  color_symm x y := by
    cases x <;> cases y <;> simp [augmentColor, M.color_symm]
  weight := augmentWeight M
  weight_symm x y := by
    cases x <;> cases y <;> simp [augmentWeight, M.weight_symm]
  weight_nonneg x y := by
    cases x <;> cases y <;> simp [augmentWeight, M.weight_nonneg] <;> norm_num
  weight_le_one x y := by
    cases x <;> cases y <;> simp [augmentWeight, M.weight_le_one] <;> norm_num
  covers x y z := by
    intro hc₁ hc₂
    rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
    · exact M.covers _ _ _ hc₁ hc₂
    · simp only [augmentWeight]; linarith [M.weight_nonneg x y]
    · simp only [augmentWeight]; linarith [M.weight_nonneg x z]
    · norm_num [augmentWeight]
    · simp only [augmentWeight]; linarith [M.weight_nonneg y z]
    · norm_num [augmentWeight]
    · norm_num [augmentWeight]
    · norm_num [augmentWeight]

private theorem expect_augment (M : FiniteModel V) (added : Color) (s : ℝ)
    (h₀ : 0 ≤ s) (h₁ : s ≤ 1) (f : V ⊕ Unit → ℝ) :
    FlagSampling.expect (M.augment added s h₀ h₁).vertexMass f =
      (1 - s) * FlagSampling.expect M.vertexMass (fun x => f (.inl x)) + s * f (.inr ()) := by
  unfold FlagSampling.expect
  rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), mul_sum]
  congr 1
  apply sum_congr rfl
  intro x _
  change (1 - s) * M.vertexMass x * f (.inl x) = (1 - s) * (M.vertexMass x * f (.inl x))
  ring

private theorem expect_const (M : FiniteModel V) (a : ℝ) :
    FlagSampling.expect M.vertexMass (fun _ => a) = a := by
  rw [FlagSampling.expect, ← sum_mul, M.vertexMass_total, one_mul]

private theorem augment_fee (M : FiniteModel V) (added c : Color) (s : ℝ)
    (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    (M.augment added s h₀ h₁).fee c = (1 - s)^2 * M.fee c +
      if added = c then s * (1 - s) + s^2 / 3 else 0 := by
  let N := M.augment added s h₀ h₁
  let cross : ℝ := if added = c then 1 / 2 else 0
  let self : ℝ := if added = c then 1 / 3 else 0
  have hOld (x : V) : N.rowFee c (.inl x) = (1 - s) * M.rowFee c x + s * cross := by
    unfold rowFee
    rw [expect_augment]
    rfl
  have hNew : N.rowFee c (.inr ()) = (1 - s) * cross + s * self := by
    unfold rowFee
    rw [expect_augment]
    change (1 - s) * FlagSampling.expect M.vertexMass (fun _ => cross) + s * self = _
    rw [expect_const]
  change N.fee c = _
  unfold fee
  rw [expect_augment, hNew]
  simp_rw [hOld]
  rw [FlagSampling.expect_linear, expect_const]
  by_cases h : added = c <;> simp [cross, self, h] <;> ring

theorem augment_blue_fees (M : FiniteModel V) (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    (M.augment .blue s h₀ h₁).bothFees = Variation.moreBlue s M.bothFees := by
  apply Prod.ext <;> simp [bothFees, augment_fee, Variation.moreBlue] <;> ring

theorem augment_red_fees (M : FiniteModel V) (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    (M.augment .red s h₀ h₁).bothFees = Variation.moreRed s M.bothFees := by
  apply Prod.ext <;> simp [bothFees, augment_fee, Variation.moreRed, Variation.moreBlue] <;> ring

/-- Feasible fee pairs of finite weighted models. -/
def attainable : Set Variation.Fee :=
  {v | ∃ (A : Type) (f : Fintype A) (M : @FiniteModel A f), M.bothFees = v}

theorem attained_minimum_balanced {A : Type} [Fintype A] (M : FiniteModel A)
    (hmin : ∀ w ∈ attainable, max (M.fee .red) (M.fee .blue) ≤ max w.1 w.2) :
    M.fee .red = M.fee .blue := by
  refine Variation.fees_equal_at_minimum (v := M.bothFees)
    ⟨M.fee_nonneg _, M.fee_nonneg _⟩ ?_ ?_ hmin
  · intro s hs ht
    exact ⟨A ⊕ Unit, inferInstance, M.augment .blue s hs.le ht.le,
      M.augment_blue_fees s hs.le ht.le⟩
  · intro s hs ht
    exact ⟨A ⊕ Unit, inferInstance, M.augment .red s hs.le ht.le,
      M.augment_red_fees s hs.le ht.le⟩

end FiniteModel

end Jacobson




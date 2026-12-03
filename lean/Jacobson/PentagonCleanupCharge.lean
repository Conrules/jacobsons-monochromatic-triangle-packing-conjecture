
import Jacobson.PentagonCleanup

/-! The complete wrong-edge charge after the simultaneous reassignment.
The error correction is charged only to pairs of reassigned vertices. -/
namespace Jacobson.Pentagon.Cleanup

open Finset

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (χ : Coloring V) (label : V → Fin 5) (threshold : ℝ)

private def completedLabel (x : V) : Fin 5 :=
  (cleanLabel χ label threshold x).getD (label x)

private theorem completedLabel_eq {x : V}
    (h : x ∉ reassigned χ label threshold) :
    completedLabel χ label threshold x = label x := by
  by_cases hx : x ∈ exceptional χ label threshold
  · cases he : cleanLabel χ label threshold x with
    | none => simp [completedLabel,he]
    | some i => exact (h ((mem_reassigned χ label threshold x).2 ⟨hx,i,he⟩)).elim
  · simp [completedLabel,cleanLabel_normal χ label threshold hx]

def finalMismatch (x y : V) : ℝ :=
  match cleanLabel χ label threshold x with
  | some i => goodError χ label threshold x y i
  | none => 0

def finalWrongTotal : ℝ := (∑ x, ∑ y, finalMismatch χ label threshold x y)/2

private theorem finalMismatch_le_completed (x y : V) :
    finalMismatch χ label threshold x y ≤
      mismatch χ x y (completedLabel χ label threshold x) (completedLabel χ label threshold y) := by
  cases hx : cleanLabel χ label threshold x <;> cases hy : cleanLabel χ label threshold y <;>
    simp only [finalMismatch,completedLabel,goodError,hx,hy,Option.getD_some,Option.getD_none] <;>
    first | exact le_rfl | exact (mismatch_box χ _ _ _ _).1

private theorem finalMismatch_le_one (x y : V) :
    finalMismatch χ label threshold x y ≤ 1 :=
  (finalMismatch_le_completed χ label threshold x y).trans (mismatch_box χ _ _ _ _).2

private theorem completedLabel_charge (x : V) :
    wrongDegree χ label x (completedLabel χ label threshold x) ≤ wrongDegree χ label x (label x) := by
  by_cases hx : x ∈ reassigned χ label threshold
  · obtain ⟨hx,i,hi⟩ := (mem_reassigned χ label threshold x).1 hx
    rw [show completedLabel χ label threshold x = i by simp [completedLabel,hi]]
    exact (cleanLabel_good χ label threshold hi).trans ((mem_exceptional χ label threshold x).1 hx).le
  · rw [completedLabel_eq χ label threshold hx]

private theorem finalMismatch_charge (x y : V) :
    finalMismatch χ label threshold x y ≤
      mismatch χ x y (completedLabel χ label threshold x) (label y) +
      mismatch χ x y (label x) (completedLabel χ label threshold y) -
      mismatch χ x y (label x) (label y) +
      2*(indicator (reassigned χ label threshold) x * indicator (reassigned χ label threshold) y) := by
  let A := reassigned χ label threshold
  let p := completedLabel χ label threshold
  change finalMismatch χ label threshold x y ≤
    mismatch χ x y (p x) (label y) + mismatch χ x y (label x) (p y) -
      mismatch χ x y (label x) (label y) + 2*(indicator A x * indicator A y)
  have h := finalMismatch_le_completed χ label threshold x y
  change _ ≤ mismatch χ x y (p x) (p y) at h
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ A
    · have hl := finalMismatch_le_one χ label threshold x y
      have h₁ := (mismatch_box χ x y (p x) (label y)).1
      have h₂ := (mismatch_box χ x y (label x) (p y)).1
      have h₃ := (mismatch_box χ x y (label x) (label y)).2
      simp only [indicator,if_pos hx,if_pos hy,mul_one]
      linarith only [hl,h₁,h₂,h₃]
    · have he : p y = label y := completedLabel_eq χ label threshold hy
      simpa only [he,indicator,if_neg hy,mul_zero,add_sub_cancel_right,add_zero] using h
  · have he : p x = label x := completedLabel_eq χ label threshold hx
    simpa only [he,indicator,if_neg hx,zero_mul,mul_zero,add_sub_cancel_left,add_zero] using h

theorem finalWrongTotal_bound :
    finalWrongTotal χ label threshold ≤ wrongTotal χ label + ((reassigned χ label threshold).card:ℝ)^2 := by
  let A := reassigned χ label threshold
  let p := completedLabel χ label threshold
  let orig := ∑ x, wrongDegree χ label x (label x)
  let one := ∑ x, wrongDegree χ label x (p x)
  have hflip : (∑ x,∑ y, mismatch χ x y (label x) (p y)) = one := by
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro x _
    exact mismatch_symm χ x y (label x) (p y)
  have ht : (∑ x,∑ y, 2*(indicator A x * indicator A y)) = 2*((A.card:ℝ)^2) := by
    simp_rw [← mul_sum,sum_indicator,← sum_mul,sum_indicator,sq]
  have hs := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ)
    (fun y _ => finalMismatch_charge χ label threshold x y))
  simp only [sum_add_distrib,sum_sub_distrib] at hs
  change (∑ x,∑ y,finalMismatch χ label threshold x y) ≤ one +
    (∑ x,∑ y,mismatch χ x y (label x) (p y)) - orig +
    (∑ x,∑ y,2*(indicator A x*indicator A y)) at hs
  rw [hflip,ht] at hs
  have hle : one ≤ orig := sum_le_sum (fun x _ => completedLabel_charge χ label threshold x)
  unfold finalWrongTotal wrongTotal
  change (∑ x,∑ y,finalMismatch χ label threshold x y)/2 ≤ orig/2+(A.card:ℝ)^2
  linarith only [hs,hle]

end

end Jacobson.Pentagon.Cleanup


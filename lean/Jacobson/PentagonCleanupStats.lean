
import Jacobson.PentagonWrongEdges
import Jacobson.FiniteEmbedding

/-! Ordered counting for the exceptional-vertex budget. The symmetric
error function is zero on the diagonal, so ordered totals count each
unordered wrong edge exactly twice. -/
namespace Jacobson.Pentagon.Cleanup

open Finset FiniteEmbedding

variable {V : Type*} [DecidableEq V] (χ : Coloring V)

def mismatch (x y : V) (i j : Fin 5) : ℝ :=
  if h : x ≠ y then
    if i ≠ j ∧ χ (pair x y h) ≠ BadModel.templateColor i j then 1 else 0
  else 0

theorem mismatch_symm (x y : V) (i j : Fin 5) : mismatch χ x y i j = mismatch χ y x j i := by
  by_cases h : x = y
  · subst y
    simp [mismatch]
  · simp only [mismatch,dif_pos h,dif_pos (Ne.symm h)]
    rw [← pair_symm h,templateColor_symmetric j i]
    simp only [ne_comm (a := j) (b := i)]

theorem mismatch_box (x y : V) (i j : Fin 5) :
    0 ≤ mismatch χ x y i j ∧ mismatch χ x y i j ≤ 1 := by
  unfold mismatch
  split
  · split <;> norm_num
  · norm_num

variable [Fintype V] (label : V → Fin 5)

def wrongDegree (x : V) (i : Fin 5) : ℝ := ∑ y, mismatch χ x y i (label y)

noncomputable def wrongTotal : ℝ := (∑ x, wrongDegree χ label x (label x))/2

theorem wrongTotal_eq :
    wrongTotal χ label = ((wrongCrossEdges χ label).card:ℝ) := by
  let f (e : Edge V) : ℝ := if e ∈ wrongCrossEdges χ label then 1 else 0
  have he (x y : V) : mismatch χ x y (label x) (label y) = extend 0 f x y := by
    by_cases h : x=y
    · subst y
      simp [mismatch,extend]
    · have hh := wrongCross_pair_iff χ label x y h
      change pair x y h ∈ wrongCrossEdges χ label ↔
        label x ≠ label y ∧ χ (pair x y h) ≠ _ at hh
      simp [mismatch,extend,f,h,hh]
  have hf : coverMass f = ((wrongCrossEdges χ label).card:ℝ) := by
    unfold coverMass f
    rw [← sum_filter]
    simp
  unfold wrongTotal wrongDegree
  simp_rw [he]
  rw [ordered_sum,hf]
  ring

noncomputable def indicator (A : Finset V) (x : V) : ℝ := if x ∈ A then 1 else 0

omit [Fintype V] in
theorem indicator_nonneg (A : Finset V) (x : V) : 0 ≤ indicator A x := by
  unfold indicator
  split <;> norm_num

theorem sum_indicator (A : Finset V) : (∑ x, indicator A x) = (A.card:ℝ) := by
  unfold indicator
  rw [← sum_filter]
  simp

private theorem paired_charge (A : Finset V) :
    2*(∑ x ∈ A, wrongDegree χ label x (label x)) =
      ∑ x : V, ∑ y : V, (indicator A x + indicator A y)*mismatch χ x y (label x) (label y) := by
  let w (x y : V) := mismatch χ x y (label x) (label y)
  have h₁ (x : V) : indicator A x * wrongDegree χ label x (label x) =
      if x ∈ A then wrongDegree χ label x (label x) else 0 := by
    unfold indicator
    split <;> simp
  have hs : (∑ x : V, ∑ y : V, indicator A x * w x y) =
      ∑ x ∈ A, wrongDegree χ label x (label x) := by
    calc
      _ = ∑ x, (if x ∈ A then wrongDegree χ label x (label x) else 0) := by
        apply sum_congr rfl
        intro x _
        rw [← mul_sum]
        exact h₁ x
      _ = _ := by rw [← sum_filter]; simp
  have ht : (∑ x : V, ∑ y : V, indicator A y * w x y) =
      ∑ x : V, ∑ y : V, indicator A x * w x y := by
    rw [sum_comm]
    have e (x y : V) : w y x = w x y := mismatch_symm χ _ _ _ _
    simp only [e]
  have e (x y : V) : (indicator A x + indicator A y)*mismatch χ x y (label x) (label y) =
      indicator A x * w x y + indicator A y * w x y := add_mul _ _ _
  simp only [e,sum_add_distrib,ht,hs,two_mul]

theorem exceptional_charge (A : Finset V) :
    (∑ x ∈ A, wrongDegree χ label x (label x)) ≤ 2*wrongTotal χ label ∧
      (∑ x ∈ A, wrongDegree χ label x (label x)) ≤ wrongTotal χ label + (A.card:ℝ)^2/2 := by
  let w (x y : V) := mismatch χ x y (label x) (label y)
  let a := indicator A
  have two (x y : V) : (a x+a y)*w x y ≤ 2*w x y := by
    apply mul_le_mul_of_nonneg_right _ (mismatch_box χ _ _ _ _).1
    unfold a indicator
    split <;> split <;> norm_num
  have one (x y : V) : (a x+a y)*w x y ≤ w x y+a x*a y := by
    have h : 0 ≤ w x y ∧ w x y ≤ 1 := mismatch_box χ _ _ _ _
    unfold a indicator
    split <;> split <;> nlinarith only [h.1,h.2]
  have hpair := paired_charge χ label A
  constructor
  · have H := sum_le_sum (s := univ) (fun x _ =>
      sum_le_sum (s := univ) (fun y _ => two x y))
    have H' := hpair.trans_le H
    simp_rw [← mul_sum] at H'
    change _ ≤ 2*(∑ x, wrongDegree χ label x (label x)) at H'
    unfold wrongTotal
    linarith only [H']
  · have H := sum_le_sum (s := univ) (fun x _ =>
      sum_le_sum (s := univ) (fun y _ => one x y))
    have hs : (∑ x, ∑ y, a x*a y) = (A.card:ℝ)^2 := by
      change (∑ x, ∑ y, indicator A x * indicator A y) = _
      simp_rw [← mul_sum,sum_indicator,← sum_mul,sum_indicator,sq]
    simp only [sum_add_distrib,hs] at H
    have H' : 2*(∑ x ∈ A, wrongDegree χ label x (label x)) ≤
        (∑ x, wrongDegree χ label x (label x)) + (A.card:ℝ)^2 := hpair.trans_le H
    unfold wrongTotal
    linarith only [H']

end Jacobson.Pentagon.Cleanup


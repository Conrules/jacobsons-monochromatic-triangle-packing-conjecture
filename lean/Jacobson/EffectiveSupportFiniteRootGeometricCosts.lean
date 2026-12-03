
import Jacobson.EffectiveSupportFiniteRootPricing

/-! Integrate the two classes of witness inequalities over the original
finite weighted graph, keeping one common total edge-weight budget. -/
namespace Jacobson.FiniteModel.PentagonRoots

open Finset EffectiveSupport
open scoped BigOperators

noncomputable section

variable {V : Type} [Fintype V] {M : FiniteModel V}

private def jointMean (r : PentagonRoots M) (f : Fin 5 → Fin 5 → V → V → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ x, ∑ y, r.classWeight i x*r.classWeight j y*f i j x y

private theorem jointMean_add (r : PentagonRoots M) (f g : Fin 5 → Fin 5 → V → V → ℝ) :
    r.jointMean (fun i j x y => f i j x y+g i j x y) = r.jointMean f+r.jointMean g := by
  simp only [jointMean,mul_add,sum_add_distrib]

private theorem jointMean_le (r : PentagonRoots M) {a b : Fin 5 → Fin 5 → V → V → ℝ}
    (h : ∀ i j x y, Pentagon.Clone (r.attachment x) i → Pentagon.Clone (r.attachment y) j →
      a i j x y ≤ b i j x y) :
    r.jointMean a ≤ r.jointMean b := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  by_cases hx : Pentagon.Clone (r.attachment x) i
  · by_cases hy : Pentagon.Clone (r.attachment y) j
    · exact mul_le_mul_of_nonneg_left (h i j x y hx hy)
         (mul_nonneg (r.classWeight_nonneg i x) (r.classWeight_nonneg j y))
    · simp [classWeight,hy]
  · simp [classWeight,hx]

private theorem jointMean_exchange (r : PentagonRoots M) (f : Fin 5 → Fin 5 → V → V → ℝ) :
    r.jointMean (fun i j x y => f j i y x) = r.jointMean f := by
  unfold jointMean
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [mul_comm (r.classWeight i x) (r.classWeight j y)]

private theorem jointMean_diag (r : PentagonRoots M) (f : Fin 5 → V → V → ℝ) :
    r.jointMean (fun i j x y => if i=j then f i x y else 0) =
      ∑ i, ∑ x, ∑ y, r.classWeight i x*r.classWeight i y*f i x y := by
  unfold jointMean
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

private theorem jointMean_weight_le (r : PentagonRoots M) :
    r.jointMean (fun _ _ x y => M.weight x y) ≤ M.meanEdge M.weight := by
  have hμ (x : V) : (∑ i, r.classWeight i x) ≤ M.vertexMass x := by
    linarith only [r.classWeight_sum_add_badWeight x,r.badWeight_nonneg x]
  unfold jointMean meanEdge FlagSampling.expect
  calc
    _ = ∑ i, ∑ x, r.classWeight i x*∑ y, (∑ j, r.classWeight j y)*M.weight x y := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [mul_sum,sum_comm]
      apply sum_congr rfl
      intro y _
      simp only [sum_mul,mul_sum,mul_assoc]
    _ ≤ ∑ i, ∑ x, r.classWeight i x*∑ y, M.vertexMass y*M.weight x y := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (r.classWeight_nonneg i x)
      apply sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_right (hμ y) (M.weight_nonneg x y)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro x _
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hμ x)
        (sum_nonneg fun y _ => mul_nonneg (M.vertexMass_nonneg y) (M.weight_nonneg x y))

private theorem meanEdge_weight_eq_color_fees : M.meanEdge M.weight = M.fee .red+M.fee .blue := by
  have hx (x y : V) : M.weight x y = M.colorWeight .red x y+M.colorWeight .blue x y := by
    unfold colorWeight
    cases M.color x y <;> simp
  unfold meanEdge fee rowFee FlagSampling.expect
  simp only [mul_add,sum_add_distrib,hx]

private def internalCost (r : PentagonRoots M) : ℝ :=
  r.jointMean (fun i j x y => if i=j then M.weight x y else 0)

private def wrongCost (r : PentagonRoots M) : ℝ :=
  r.jointMean (fun i j x y => M.wrongBetween x y i j*M.weight x y)

private theorem twoCosts_le_fee (r : PentagonRoots M) :
    r.internalCost+r.wrongCost ≤ M.fee .red+M.fee .blue := by
  unfold internalCost wrongCost
  rw [← r.jointMean_add,← meanEdge_weight_eq_color_fees]
  apply le_trans _ r.jointMean_weight_le
  apply r.jointMean_le
  intro i j x y _ _
  by_cases h : i=j
  · subst j
    simp [wrongBetween]
  · simp only [if_neg h,zero_add]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (M.wrongBetween_bounds x y i j).2
      (M.weight_nonneg x y)

private theorem wrongCost_nonneg (r : PentagonRoots M) : 0 ≤ r.wrongCost := by
  unfold wrongCost jointMean
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  apply sum_nonneg
  intro x _
  apply sum_nonneg
  intro y _
  exact mul_nonneg (mul_nonneg (r.classWeight_nonneg _ _) (r.classWeight_nonneg _ _))
    (mul_nonneg (M.wrongBetween_bounds _ _ _ _).1 (M.weight_nonneg _ _))

private theorem internalCost_bound (r : PentagonRoots M) {A : ℝ}
    (hA : ∀ i, r.classMass i ≤ A) :
    squares r.classMass - A*r.meanGoodRest ≤ r.internalCost := by
  have hc := r.jointMean_le
    (a := fun i j x y => if i=j then 1-(r.attachmentRest x i+r.attachmentRest y i)/2 else 0)
    (b := fun i j x y => if i=j then M.weight x y else 0) (fun i j x y hx hy => by
      by_cases h : i=j
      · subst j
        simpa only [if_true] using r.internal_two_witnesses x y i hx hy
      · simp only [if_neg h,le_refl])
  change _ ≤ r.internalCost at hc
  rw [r.jointMean_diag] at hc
  apply le_trans _ hc
  have hpoint (i : Fin 5) :
      (∑ x,∑ y, r.classWeight i x*r.classWeight i y*
        (1-(r.attachmentRest x i+r.attachmentRest y i)/2)) =
      (r.classMass i)^2-r.classMass i*(∑ x, r.classWeight i x*r.attachmentRest x i) := by
    let v := r.classWeight i
    let F (x : V) := v x*r.attachmentRest x i
    have e (x y : V) : v x*v y*(1-(r.attachmentRest x i+r.attachmentRest y i)/2) =
      v x * v y-(F x*v y + v x*F y)/2 := by unfold F; ring
    change (∑ x,∑ y,v x*v y*(1-(r.attachmentRest x i+r.attachmentRest y i)/2)) = _
    simp only [e,sum_sub_distrib,sum_add_distrib,← sum_div,← mul_sum,← sum_mul]
    change _ = (∑ x, v x)^2-(∑ x, v x)*(∑ x, F x)
    ring
  simp only [hpoint,sum_sub_distrib,squares,meanGoodRest]
  apply sub_le_sub_left
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right (hA i)
  apply sum_nonneg
  intro x _
  exact mul_nonneg (r.classWeight_nonneg _ _) (sum_nonneg fun j _ => by
    split_ifs <;> first | exact le_rfl | exact M.weight_nonneg _ _)

private theorem wrongGood_eq_jointMean (r : PentagonRoots M) :
    r.wrongGoodOrderedMass = r.jointMean (fun i j x y => M.wrongBetween x y i j) := by
  have hs (i : Fin 5) (x : V) :
      (∑ j,∑ y, r.classWeight j y*M.wrongBetween x y i j) =
        r.conditionalWrongGoodMass i x := by
    rw [← sum_erase_add univ _ (mem_univ i)]
    have hz : (∑ y, r.classWeight i y*M.wrongBetween x y i i) = 0 := by simp [wrongBetween]
    rw [hz,add_zero]
    apply sum_congr rfl
    intro j hj
    have H := (mem_erase.mp hj).1
    apply sum_congr rfl
    intro y _
    simp [wrongBetween,Ne.symm H]
  unfold wrongGoodOrderedMass jointMean
  apply sum_congr rfl
  intro i _
  simp_rw [← hs, mul_sum,mul_assoc]
  exact sum_comm

private theorem witnessCost_budget (r : PentagonRoots M) {A : ℝ}
    (hA : ∀ i, r.classMass i ≤ A) :
    r.jointMean (fun i j x _ => r.witnessCost x i j) ≤ A*r.meanGoodRest := by
  unfold jointMean meanGoodRest
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  have h₀ (j : Fin 5) (x : V) :
      (∑ y, r.classWeight i x*r.classWeight j y*r.witnessCost x i j) ≤
        A*(r.classWeight i x*r.witnessCost x i j) := by
    have hf (y : V) : r.classWeight i x*r.classWeight j y*r.witnessCost x i j =
        r.classWeight j y*(r.classWeight i x*r.witnessCost x i j) := by ring
    simp only [hf,← sum_mul]
    exact mul_le_mul_of_nonneg_right (hA j)
      (mul_nonneg (r.classWeight_nonneg i x) (r.witnessCost_nonneg x i j))
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [← r.witnessCost_sum x i,mul_sum,mul_sum]
  exact sum_le_sum fun j _ => h₀ j x

private theorem wrongCost_bound (r : PentagonRoots M) {A : ℝ}
    (hA : ∀ i, r.classMass i ≤ A) :
    r.wrongGoodOrderedMass ≤ r.wrongCost+2*A*r.meanGoodRest := by
  rw [r.wrongGood_eq_jointMean]
  have h := r.jointMean_le
    (a := fun i j x y => M.wrongBetween x y i j)
    (b := fun i j x y => (M.wrongBetween x y i j*M.weight x y+r.witnessCost x i j) +
      r.witnessCost y j i) (fun i j x y hx hy => by
      by_cases hb : i ≠ j ∧ asBool (M.color x y) ≠ Pentagon.red i j
      · have h := r.wrong_witness_cover x y hb.1 hx hy hb.2
        unfold wrongBetween witnessCost
        rw [if_pos hb,if_neg hb.1,if_neg hb.1.symm,wrongWitness_symmetric j i]
        simpa using h
      · simp only [wrongBetween,if_neg hb,zero_mul,zero_add]
        exact add_nonneg (r.witnessCost_nonneg _ _ _) (r.witnessCost_nonneg _ _ _))
  simp only [jointMean_add] at h
  rw [r.jointMean_exchange (fun i j x _ => r.witnessCost x i j)] at h
  have hBudget := r.witnessCost_budget hA
  change _ ≤ r.wrongCost + _ + _ at h
  linarith only [h,hBudget]

/-- The two witness charges from the same weighted coloring imply the
mass-square and wrong-edge estimates needed by the direct geometry row. -/
theorem geometric_cost_bounds (r : PentagonRoots M)
    (hfee : M.fee .red+M.fee .blue ≤ 1/5) {A : ℝ} (hA : ∀ i, r.classMass i ≤ A) :
    squares r.classMass ≤ 1/5 + A*r.meanGoodRest ∧
      r.wrongGoodOrderedMass ≤ 1/5-squares r.classMass+3*A*r.meanGoodRest := by
  have h₁ := r.internalCost_bound hA
  have h₂ := r.wrongCost_bound hA
  have h₃ := r.twoCosts_le_fee.trans hfee
  have h₀ := r.wrongCost_nonneg
  constructor <;> linarith only [h₁,h₂,h₃,h₀]

theorem exists_local_partition_of_small_root_charge (r : PentagonRoots M)
    (hfee : M.fee .red+M.fee .blue ≤ 1/5)
    (hsmall : 1200000*r.badMass+634200*r.meanGoodRest < 101) :
    ∃ label : V → Fin 5, (∀ i, |M.partMass label i-1/5| < 53/10000) ∧
      M.wrongCrossMass label < 505/10000000 :=
  r.exists_local_partition_of_geometric_budget
    (fun _ hA => (r.geometric_cost_bounds hfee hA).1)
    (fun _ hA => (r.geometric_cost_bounds hfee hA).2) hsmall

end

end Jacobson.FiniteModel.PentagonRoots


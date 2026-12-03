import Jacobson.EffectiveSupportFiniteRootColumns

namespace Jacobson.FiniteModel.PentagonRoots

open Finset FlagSampling
open scoped BigOperators

variable {V : Type} [Fintype V] {M : FiniteModel V}

theorem classMass_pos_of_bootstrap {r : PentagonRoots M}
    (hm : r.NearMinimum Pentagon.rootTolerance)
    (hdegree : ∀ x, 0 < M.vertexMass x → |M.centeredTotalRowFee x| ≤ Pentagon.defectScale)
    (hroot : ∀ j, 1/5-Pentagon.costGap-Pentagon.defectScale ≤ M.totalRowFee (r.vertex j))
    (hfee : M.fee .red+M.fee .blue ≤ 1/5) (hW : r.weightSum ≤ Pentagon.rootWeightBound) (j : Fin 5) :
    0 < r.classMass j := by
  have hM : r.classDeviation ≤ 2 := by
    simpa only [classDeviation,mul_zero,sub_zero] using
      Pentagon.five_class_deviation_from_min r.classMass r.badMass 0
        r.classMass_sum r.badMass_nonneg (by norm_num) r.classMass_nonneg
  have hE := residual_budget_for_bootstrap hm hdegree hfee hW
  have hC : 0 < Pentagon.badCharge := by
    norm_num [Pentagon.badCharge,Pentagon.rootWeightBound,Pentagon.defectScale,Pentagon.rootTolerance]
  have hD : 0 ≤ 5*Pentagon.defectScale := by norm_num [Pentagon.defectScale]
  have hQ := residualMass_nonneg hm
  have hB := mul_nonneg hC.le r.badMass_nonneg
  have hBudgetBound := mul_le_mul_of_nonneg_left hM hD
  unfold Pentagon.residualBudget at hE
  have hQ' : r.residualMass Pentagon.rootTolerance ≤ 5*Pentagon.defectScale*2+Pentagon.rootTolerance/2 := by
    linarith only [hE,hBudgetBound,hB]
  have hB' : r.badMass ≤ (5*Pentagon.defectScale*2+Pentagon.rootTolerance/2)/Pentagon.badCharge := by
    apply (le_div_iff₀ hC).2
    linarith only [hE,hBudgetBound,hQ]
  have hcol := column_estimate_for_bootstrap hm hdegree hroot hW (m := 0) r.classMass_nonneg j
  norm_num [Pentagon.badCharge,Pentagon.rootWeightBound,Pentagon.defectScale,Pentagon.rootTolerance,
    Pentagon.costGap] at hQ' hB' hcol
  linarith only [hQ',hB',hcol]

/-- Conditional attachment means used by the column equations.
The diagonal is excluded from the two directed sums. -/
noncomputable def attachmentMean (r : PentagonRoots M) (i j : Fin 5) : ℝ :=
  if i=j then 0 else r.columnWeight i j/r.classMass i

noncomputable def symmetricAttachment (r : PentagonRoots M) (i j : Fin 5) : ℝ :=
  (r.attachmentMean i j+r.attachmentMean j i)/2

noncomputable def skewAttachment (r : PentagonRoots M) (i j : Fin 5) : ℝ :=
  (r.classMass i+r.classMass j)*(r.attachmentMean j i-r.attachmentMean i j)/2

theorem symmetricAttachment_nonneg (r : PentagonRoots M) (i j : Fin 5) :
    0 ≤ r.symmetricAttachment i j := by
  have h (a b : Fin 5) : 0 ≤ r.attachmentMean a b := by
    unfold attachmentMean
    split
    · exact le_rfl
    · exact div_nonneg (r.columnWeight_nonneg a b) (r.classMass_nonneg a)
  exact div_nonneg (add_nonneg (h i j) (h j i)) (by norm_num)

theorem symmetricAttachment_symm (r : PentagonRoots M) (i j : Fin 5) :
    r.symmetricAttachment i j = r.symmetricAttachment j i := by
  simp only [symmetricAttachment,add_comm]

theorem mul_attachmentMean (r : PentagonRoots M) {i j : Fin 5}
    (hpos : 0 < r.classMass i) (hij : i ≠ j) :
    r.classMass i*r.attachmentMean i j = r.columnWeight i j := by
  rw [attachmentMean,if_neg hij]
  field_simp

theorem sum_attachmentMean_erase (r : PentagonRoots M) (i : Fin 5) :
    (∑ j ∈ Finset.univ.erase i, r.attachmentMean i j) = ∑ j, r.attachmentMean i j := by
  have h := Finset.sum_erase_add Finset.univ (r.attachmentMean i) (Finset.mem_univ i)
  simpa only [attachmentMean,if_true,add_zero] using h

theorem sum_attachmentMean_erase_column (r : PentagonRoots M) (j : Fin 5) :
    (∑ i ∈ Finset.univ.erase j, r.attachmentMean i j) = ∑ i, r.attachmentMean i j := by
  have h := Finset.sum_erase_add Finset.univ (fun i => r.attachmentMean i j) (Finset.mem_univ j)
  simpa only [attachmentMean,if_true,add_zero] using h

private theorem columnWeight_erase_eq_rest (r : PentagonRoots M) (i : Fin 5) :
    (∑ j ∈ Finset.univ.erase i, r.columnWeight i j) =
      ∑ x, r.classWeight i x*r.attachmentRest x i := by
  unfold columnWeight
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have h : r.attachmentRest x i = ∑ j ∈ Finset.univ.erase i, M.weight x (r.vertex j) := by
    unfold attachmentRest
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
    simp only [if_true,add_zero]
    exact Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_erase.1 hj).1
  rw [h]

theorem attachmentMean_row_bound {r : PentagonRoots M} {κ d m : ℝ} (hm : r.NearMinimum κ)
    (hdegree : ∀ x, 0 < M.vertexMass x → |M.centeredTotalRowFee x| ≤ d)
    (hm₀ : 0 < m) (hclass : ∀ i, m ≤ r.classMass i) (i : Fin 5) :
    (∑ j, r.attachmentMean i j) ≤ r.weightSum+20*d+2*r.residualMass κ/m := by
  let a := r.classMass i
  have ha : 0 < a := hm₀.trans_le (hclass i)
  have hQ : r.classResidual κ i ≤ r.residualMass κ :=
    Finset.single_le_sum (fun j _ => classResidual_nonneg hm j) (Finset.mem_univ i)
  have hraw := r.class_weighted_upper i (fun x => r.attachmentRest x i)
    (fun x => r.weightSum+20*d+2*r.attachmentResidual κ x i) (fun x hx hc => by
      have h := r.defect_le_twice_residual x hc κ
      have hu := (abs_le.mp (hdegree x hx)).1
      have hu₀ := (abs_le.mp (hdegree (r.vertex i) (r.positive i))).2
      unfold replacementDefect at h
      unfold centeredTotalRowFee at hu hu₀
      linarith only [h,hu,hu₀,r.rootRest_le_weightSum i,hm.tolerance_nonneg])
  have hraw' : (∑ j ∈ Finset.univ.erase i, r.columnWeight i j) ≤
      (r.weightSum+20*d)*a+2*r.classResidual κ i := by
    rw [r.columnWeight_erase_eq_rest i]
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,
      show ∀ a b : ℝ, a*(2*b) = 2*(a*b) by intros; ring,← Finset.mul_sum] at hraw
    unfold a classMass classResidual
    linarith only [hraw]
  have he : a*(∑ j, r.attachmentMean i j) = ∑ j ∈ Finset.univ.erase i, r.columnWeight i j := by
    rw [← r.sum_attachmentMean_erase i,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => r.mul_attachmentMean ha (Finset.mem_erase.1 hj).1.symm
  rw [← he] at hraw'
  have hfrac : 2*r.classResidual κ i/a ≤ 2*r.residualMass κ/m :=
    (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (classResidual_nonneg hm i)) hm₀ (hclass i)).trans
      (div_le_div_of_nonneg_right (by linarith only [hQ]) hm₀.le)
  have hmul : (2*r.classResidual κ i/a)*a = 2*r.classResidual κ i :=
    div_mul_cancel₀ _ ha.ne'
  have hnorm : (∑ j, r.attachmentMean i j) ≤ r.weightSum+20*d+2*r.classResidual κ i/a := by
    apply (mul_le_mul_iff_right₀ ha).1
    rw [mul_add, mul_comm a (2*r.classResidual κ i/a), hmul, mul_comm a (r.weightSum+20*d)]
    exact hraw'
  linarith only [hnorm,hfrac]

theorem attachmentMean_column_bound {r : PentagonRoots M} {κ d m : ℝ} (hm : r.NearMinimum κ)
    (hdegree : ∀ x, 0 < M.vertexMass x → |M.centeredTotalRowFee x| ≤ d)
    (hm₀ : 0 < m) (hclass : ∀ i, m ≤ r.classMass i) (j : Fin 5) :
    (∑ i, r.attachmentMean i j) ≤ r.weightSum+40*d+2*r.residualMass κ/m := by
  rw [← r.sum_attachmentMean_erase_column j]
  have hp (i : Fin 5) (hi : i ∈ (Finset.univ : Finset (Fin 5)).erase j) :
      r.attachmentMean i j ≤ r.rootEdgeWeight i (otherNeighbor i j)+10*d+2*r.classResidual κ i/m := by
    have hij := (Finset.mem_erase.1 hi).1
    have ha := hm₀.trans_le (hclass i)
    have h₀ := columnWeight_le_otherNeighbor hm hdegree hij
    have hmul : (2*r.classResidual κ i/r.classMass i)*r.classMass i = 2*r.classResidual κ i :=
      div_mul_cancel₀ _ ha.ne'
    have h₁ : r.attachmentMean i j ≤ r.rootEdgeWeight i (otherNeighbor i j)+10*d+
        2*r.classResidual κ i/r.classMass i := by
      rw [attachmentMean,if_neg hij]
      apply (div_le_iff₀ ha).2
      rw [add_mul,hmul]
      nlinarith only [h₀]
    have h₂ : 2*r.classResidual κ i/r.classMass i ≤ 2*r.classResidual κ i/m :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (classResidual_nonneg hm i)) hm₀ (hclass i)
    linarith only [h₁,h₂]
  have hs := Finset.sum_le_sum (s := Finset.univ.erase j) hp
  simp only [Finset.sum_add_distrib] at hs
  have he : (∑ _i ∈ (Finset.univ : Finset (Fin 5)).erase j, (10:ℝ)*d) = 40*d := by
    simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num <;> ring
  rw [he] at hs
  have hQ : (∑ i ∈ Finset.univ.erase j, r.classResidual κ i) ≤ r.residualMass κ :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => classResidual_nonneg hm i)
  simp only [div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum] at hs ⊢
  have hQ' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by norm_num : (0:ℝ) ≤ 2))
    (inv_nonneg.mpr hm₀.le)
  linarith only [hs,hQ',r.otherNeighbor_weight_sum j]

theorem symmetricAttachment_row_bound {r : PentagonRoots M} {κ d m : ℝ} (hm : r.NearMinimum κ)
    (hdegree : ∀ x, 0 < M.vertexMass x → |M.centeredTotalRowFee x| ≤ d)
    (hm₀ : 0 < m) (hclass : ∀ i, m ≤ r.classMass i) (i : Fin 5) :
    (∑ j, r.symmetricAttachment i j) ≤ r.weightSum+30*d+2*r.residualMass κ/m := by
  have hR := attachmentMean_row_bound hm hdegree hm₀ hclass i
  have hC := attachmentMean_column_bound hm hdegree hm₀ hclass i
  have he : (∑ j, r.symmetricAttachment i j) =
      ((∑ j, r.attachmentMean i j)+(∑ j, r.attachmentMean j i))/2 := by
    simp only [symmetricAttachment,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib]
  rw [he]
  linarith only [hR,hC]

noncomputable def classCenteredMoment (r : PentagonRoots M) (i : Fin 5) : ℝ :=
  ∑ x, r.classWeight i x*M.centeredTotalRowFee x

noncomputable def badColumnWeight (r : PentagonRoots M) (i : Fin 5) : ℝ :=
  ∑ x, r.badWeight x*M.weight x (r.vertex i)

theorem totalRowFee_eq_column_sum (r : PentagonRoots M) (i : Fin 5) :
    M.totalRowFee (r.vertex i) = (∑ j, r.columnWeight j i)+r.badColumnWeight i := by
  rw [M.totalRowFee_eq_expect_weight]
  rw [show M.weight (r.vertex i) = fun x => M.weight x (r.vertex i) from funext fun x => M.weight_symm _ _]
  exact (r.mean_partition (fun x => M.weight x (r.vertex i))).symm

theorem columnWeight_row_sum (r : PentagonRoots M) (κ : ℝ) (i : Fin 5) :
    (∑ j, r.columnWeight i j) =
      r.classMass i+r.classResidual κ i-5*(r.classCenteredMoment i-r.classMass i*M.centeredTotalRowFee (r.vertex i))-
        r.classMass i*κ/2 := by
  calc
    _ = ∑ x, r.classWeight i x*r.attachmentTotal x := by
      unfold columnWeight attachmentTotal
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = ∑ x, (r.classWeight i x + r.classWeight i x*r.attachmentResidual κ x i -
        5*(r.classWeight i x*M.centeredTotalRowFee x) +
        5*(r.classWeight i x*M.centeredTotalRowFee (r.vertex i))-(κ/2)*r.classWeight i x) := by
      apply Finset.sum_congr rfl
      intro x _
      unfold attachmentResidual
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
        classMass,classResidual,classCenteredMoment]
      ring

/-- The actual root column is the symmetric Laplacian plus the class
residuals, degree corrections, and the antisymmetric attachment term. -/
theorem root_column_identity (r : PentagonRoots M) (κ : ℝ) (i : Fin 5)
    (hpos : ∀ j, 0 < r.classMass j) :
    M.totalRowFee (r.vertex i) =
      r.classMass i - (∑ j, r.symmetricAttachment i j*(r.classMass i-r.classMass j))+
        r.classResidual κ i-5*(r.classCenteredMoment i-r.classMass i*M.centeredTotalRowFee (r.vertex i))-
        r.classMass i*κ/2+r.badColumnWeight i+∑ j, r.skewAttachment i j := by
  let a := r.classMass
  have hDiff (j : Fin 5) : r.columnWeight j i-r.columnWeight i j =
      r.skewAttachment i j-r.symmetricAttachment i j*(a i-a j) := by
    by_cases hij : j=i
    · subst j
      unfold skewAttachment symmetricAttachment
      simp only [sub_self,mul_zero,zero_div]
    · have h₁ := r.mul_attachmentMean (hpos i) (Ne.symm hij)
      have h₂ := r.mul_attachmentMean (hpos j) hij
      rw [← h₁,← h₂]
      unfold skewAttachment symmetricAttachment
      dsimp [a]
      ring
  have hSum := Finset.sum_congr rfl fun (j : Fin 5) (_ : j ∈ Finset.univ) => hDiff j
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib] at hSum
  have hCol := r.totalRowFee_eq_column_sum i
  have hRow := r.columnWeight_row_sum κ i
  dsimp [a] at *
  linarith only [hSum,hCol,hRow]

#print axioms classMass_pos_of_bootstrap
#print axioms symmetricAttachment_row_bound
#print axioms root_column_identity

end Jacobson.FiniteModel.PentagonRoots

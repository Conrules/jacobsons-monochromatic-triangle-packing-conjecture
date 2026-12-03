import Jacobson.EffectiveSupportFiniteRootAsymmetry
import Jacobson.PentagonRootMatrix
import Jacobson.PentagonBridge

namespace Jacobson.FiniteModel.PentagonRoots

open scoped BigOperators
open Finset FlagSampling
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {V : Type} [Fintype V] {M : FiniteModel V}

theorem classCenteredMoment_abs_le {r : PentagonRoots M} {d : ℝ}
    (hdegree : ∀ x, 0 < M.vertexMass x → |M.centeredTotalRowFee x| ≤ d) (i : Fin 5) :
    |r.classCenteredMoment i| ≤ r.classMass i*d := by
  have hp := r.class_weighted_upper i M.centeredTotalRowFee (fun _ => d)
    (fun x hx _ => (abs_le.mp (hdegree x hx)).2)
  have hn := r.class_weighted_upper i (fun x => -M.centeredTotalRowFee x) (fun _ => d)
    (fun x hx _ => by linarith [(abs_le.mp (hdegree x hx)).1])
  simp only [classCenteredMoment, mul_neg, Finset.sum_neg_distrib,
    ← Finset.sum_mul, classMass] at hp hn ⊢
  exact abs_le.mpr ⟨by linarith only [hn], hp⟩

theorem classCenteredMoment_sum_abs_le {r : PentagonRoots M} {d : ℝ}
    (hdegree : ∀ x, 0 < M.vertexMass x → |M.centeredTotalRowFee x| ≤ d) :
    |∑ i, r.classCenteredMoment i| ≤ r.badMass*d := by
  have hmean := (r.mean_partition M.centeredTotalRowFee).trans M.expect_centeredTotalRowFee
  have hp := r.bad_weighted_lower (fun x => -M.centeredTotalRowFee x) (-d)
    (fun x hx _ => by linarith [(abs_le.mp (hdegree x hx)).2])
  have hn := r.bad_weighted_lower M.centeredTotalRowFee (-d)
    (fun x hx _ => (abs_le.mp (hdegree x hx)).1)
  simp only [mul_neg,Finset.sum_neg_distrib] at hp
  change (∑ i, r.classCenteredMoment i)+(∑ x, r.badWeight x*M.centeredTotalRowFee x) = 0 at hmean
  exact abs_le.mpr ⟨by nlinarith only [hmean,hp], by nlinarith only [hmean,hn]⟩

theorem classMass_upper_deviation (r : PentagonRoots M) (i : Fin 5) :
    r.classMass i ≤ 1/5+r.classDeviation/2 := by
  have hs : (∑ i, (r.classMass i-(1/5:ℝ))) = -r.badMass := by
    rw [Finset.sum_sub_distrib,r.classMass_sum]
    norm_num
  have h := (Pentagon.coordinate_from_l1 (fun i => r.classMass i-(1/5:ℝ))
    r.badMass hs i).2
  change r.classMass i-1/5 ≤ (r.classDeviation-r.badMass)/2 at h
  linarith only [h,r.badMass_nonneg]

theorem classCenteredMoment_l1 {r : PentagonRoots M} {d : ℝ} (hd : 0 ≤ d)
    (hdegree : ∀ x, 0 < M.vertexMass x → |M.centeredTotalRowFee x| ≤ d) :
    5*(∑ i, |r.classCenteredMoment i|) ≤
      4*d+10*d*r.classDeviation+5*r.badMass*d := by
  have hD : 0 ≤ r.classDeviation := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA : 0 ≤ (1/5+r.classDeviation/2)*d := mul_nonneg (by linarith) hd
  have hpoint (i : Fin 5) : |r.classCenteredMoment i| ≤ (1/5+r.classDeviation/2)*d :=
    (classCenteredMoment_abs_le hdegree i).trans
      (mul_le_mul_of_nonneg_right (r.classMass_upper_deviation i) hd)
  have h := Pentagon.five_signed_l1 r.classCenteredMoment
    ((1/5+r.classDeviation/2)*d) (r.badMass*d) hA hpoint
      (classCenteredMoment_sum_abs_le hdegree)
  nlinarith only [h]

noncomputable def comparisonRhs (r : PentagonRoots M) (κ : ℝ) (i : Fin 5) : ℝ :=
  (M.fee .red+M.fee .blue-1/5)+
    (1-5*r.classMass i)*M.centeredTotalRowFee (r.vertex i)-r.classResidual κ i+
    5*r.classCenteredMoment i+r.classMass i*κ/2-r.badColumnWeight i-
    ∑ j, r.skewAttachment i j

theorem comparisonRhs_equation (r : PentagonRoots M) (κ : ℝ)
    (hpos : ∀ j, 0 < r.classMass j) (i : Fin 5) :
    (r.classMass i-1/5)-
      (∑ j, r.symmetricAttachment i j*((r.classMass i-1/5)-(r.classMass j-1/5))) =
      r.comparisonRhs κ i := by
  have h := r.root_column_identity κ i hpos
  have he : M.totalRowFee (r.vertex i) =
      M.fee .red+M.fee .blue+M.centeredTotalRowFee (r.vertex i) := by
    unfold centeredTotalRowFee
    ring
  simp only [sub_sub_sub_cancel_right] 
  unfold comparisonRhs
  linarith only [h,he]

theorem comparisonRhs_estimate {r : PentagonRoots M} {m : ℝ}
    (hm : r.NearMinimum Pentagon.rootTolerance)
    (hdegree : ∀ x, 0 < M.vertexMass x → |M.centeredTotalRowFee x| ≤ Pentagon.defectScale)
    (hfee : M.fee .red+M.fee .blue ≤ 1/5)
    (hfeelow : 1/5-Pentagon.costGap ≤ M.fee .red+M.fee .blue)
    (hW : r.weightSum ≤ Pentagon.rootWeightBound)
    (hm₀ : 0 < m) (hclass : ∀ i, m ≤ r.classMass i) :
    (∑ i, |r.comparisonRhs Pentagon.rootTolerance i|) ≤
      4*Pentagon.defectScale+5*Pentagon.costGap+15*Pentagon.defectScale*r.classDeviation+
      r.residualMass Pentagon.rootTolerance+(5+5*Pentagon.defectScale)*r.badMass+
      2*Pentagon.rowErrorCoefficient m*Pentagon.residualBudget r.classDeviation/m+
      Pentagon.rootTolerance/m+Pentagon.rootTolerance/2 := by
  let d := Pentagon.defectScale
  let κ := Pentagon.rootTolerance
  have hd : 0 ≤ d := by norm_num [d,Pentagon.defectScale]
  have hk : 0 ≤ κ := by norm_num [κ,Pentagon.rootTolerance]
  have hF : |M.fee .red+M.fee .blue-1/5| ≤ Pentagon.costGap :=
    abs_le.mpr ⟨by linarith only [hfeelow],by
      have hg : 0 ≤ Pentagon.costGap := by norm_num [Pentagon.costGap]
      linarith only [hfee,hg]⟩
  have hRoot (i : Fin 5) : |(1-5*r.classMass i)*M.centeredTotalRowFee (r.vertex i)| ≤
      5*d*|r.classMass i-1/5| := by
    rw [abs_mul]
    have he : |1-5*r.classMass i| = 5*|r.classMass i-1/5| := by
      rw [show 1-5*r.classMass i = -(5*(r.classMass i-1/5)) by ring,abs_neg,abs_mul]
      norm_num
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left (hdegree _ (r.positive i))
      (show 0 ≤ 5*|r.classMass i-1/5| by positivity)]
  have hBad (i : Fin 5) : 0 ≤ r.badColumnWeight i ∧ r.badColumnWeight i ≤ r.badMass := by
    constructor
    · exact Finset.sum_nonneg fun x _ => mul_nonneg (r.badWeight_nonneg x) (M.weight_nonneg x _)
    · unfold badColumnWeight badMass
      apply Finset.sum_le_sum
      intro x _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (M.weight_le_one x _) (r.badWeight_nonneg x)
  have hpoint (i : Fin 5) : |r.comparisonRhs κ i| ≤
      Pentagon.costGap+5*d*|r.classMass i-1/5|+r.classResidual κ i+
      5*|r.classCenteredMoment i|+r.classMass i*κ/2+r.badMass+|∑ j,r.skewAttachment i j| := by
    unfold comparisonRhs
    calc
      _ ≤ |M.fee .red+M.fee .blue-1/5|+
          |(1-5*r.classMass i)*M.centeredTotalRowFee (r.vertex i)|+|r.classResidual κ i|+
          |5*r.classCenteredMoment i|+|r.classMass i*κ/2|+|r.badColumnWeight i|+
          |∑ j,r.skewAttachment i j| := by
        have h₁ := abs_add_le (M.fee .red+M.fee .blue-1/5)
          ((1-5*r.classMass i)*M.centeredTotalRowFee (r.vertex i))
        have h₂ := abs_sub ((M.fee .red+M.fee .blue-1/5)+
          (1-5*r.classMass i)*M.centeredTotalRowFee (r.vertex i)) (r.classResidual κ i)
        have h₃ := abs_add_le ((M.fee .red+M.fee .blue-1/5)+
          (1-5*r.classMass i)*M.centeredTotalRowFee (r.vertex i)-r.classResidual κ i)
          (5*r.classCenteredMoment i)
        have h₄ := abs_add_le ((M.fee .red+M.fee .blue-1/5)+
          (1-5*r.classMass i)*M.centeredTotalRowFee (r.vertex i)-r.classResidual κ i+
          5*r.classCenteredMoment i) (r.classMass i*κ/2)
        have h₅ := abs_sub ((M.fee .red+M.fee .blue-1/5)+
          (1-5*r.classMass i)*M.centeredTotalRowFee (r.vertex i)-r.classResidual κ i+
          5*r.classCenteredMoment i+r.classMass i*κ/2) (r.badColumnWeight i)
        have h₆ := abs_sub ((M.fee .red+M.fee .blue-1/5)+
          (1-5*r.classMass i)*M.centeredTotalRowFee (r.vertex i)-r.classResidual κ i+
          5*r.classCenteredMoment i+r.classMass i*κ/2-r.badColumnWeight i)
          (∑ j,r.skewAttachment i j)
        linarith only [h₁,h₂,h₃,h₄,h₅,h₆]
      _ ≤ _ := by
        have hκ : |r.classMass i*κ/2| = r.classMass i*κ/2 :=
          abs_of_nonneg (div_nonneg (mul_nonneg (r.classMass_nonneg i) hk) (by norm_num))
        have hU : |5*r.classCenteredMoment i| = 5*|r.classCenteredMoment i| := by
          rw [abs_mul]; norm_num
        rw [abs_of_nonneg (classResidual_nonneg hm i),hκ,hU,abs_of_nonneg (hBad i).1]
        change _ ≤ _
        change |M.fee .red+M.fee .blue-1/5|+
          |(1-5*r.classMass i)*M.centeredTotalRowFee (r.vertex i)|+
          r.classResidual κ i+5*|r.classCenteredMoment i|+r.classMass i*κ/2+
          r.badColumnWeight i+|∑ j,r.skewAttachment i j| ≤ _
        linarith only [hF,hRoot i,(hBad i).2]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpoint i
  have hMom := classCenteredMoment_l1 (r := r) hd hdegree
  have hSkew := Pentagon.skew_row_l1_le r.classMass r.attachmentMean m r.edgeRowError hm₀ hclass
    (r.ordered_attachment_asymmetry fun i => hm₀.trans_le (hclass i))
  change (∑ i, |∑ j,r.skewAttachment i j|) ≤ 2*r.edgeRowError/m at hSkew
  have hErr := edgeRowError_bound hm hdegree hfee hW hclass
  have hErr' := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hErr (show (0:ℝ) ≤ 2 by norm_num)) hm₀.le
  have hmass : (κ/2)*(∑ i,r.classMass i) ≤ κ/2 := by
    rw [r.classMass_sum]
    nlinarith only [r.badMass_nonneg,hk]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  change _ ≤ _ at hsum
  have hmass' : (∑ i,r.classMass i)*κ/2 ≤ κ/2 := by nlinarith only [hmass]
  dsimp only [d,κ] at *
  simp only [classDeviation,residualMass] at hMom ⊢
  simp only [classDeviation,← Finset.sum_mul] at hErr' hsum
  simp only [div_eq_mul_inv] at hErr' hSkew hsum hmass' hMom ⊢
  norm_num only [Nat.cast_ofNat,one_mul] at hsum
  nlinarith only [hsum,hMom,hSkew,hErr',hmass']

noncomputable def comparisonData {r : PentagonRoots M}
    (hm : r.NearMinimum Pentagon.rootTolerance)
    (hdegree : ∀ x, 0 < M.vertexMass x → |M.centeredTotalRowFee x| ≤ Pentagon.defectScale)
    (hroot : ∀ j, 1/5-Pentagon.costGap-Pentagon.defectScale ≤ M.totalRowFee (r.vertex j))
    (hfee : M.fee .red+M.fee .blue ≤ 1/5)
    (hfeelow : 1/5-Pentagon.costGap ≤ M.fee .red+M.fee .blue)
    (hW : r.weightSum ≤ Pentagon.rootWeightBound) : Pentagon.FiveClassComparisonData := by
  classical
  let hmin := Finset.exists_min_image (Finset.univ : Finset (Fin 5)) r.classMass
    (Finset.univ_nonempty)
  let i := hmin.choose
  have hi := hmin.choose_spec.2
  exact {
    a := r.classMass, bad := r.badMass, error := r.residualMass Pentagon.rootTolerance,
    minIndex := i, kernel := r.symmetricAttachment, rhs := r.comparisonRhs Pentagon.rootTolerance,
    a_nonnegative := r.classMass_nonneg, bad_nonnegative := r.badMass_nonneg,
    error_nonnegative := residualMass_nonneg hm, mass := r.classMass_sum,
    minimal := fun j => hi j (Finset.mem_univ j),
    error_budget := residual_budget_for_bootstrap hm hdegree hfee hW,
    column_estimate := fun _ _ hc => column_estimate_for_bootstrap hm hdegree hroot hW hc i,
    kernel_nonnegative := r.symmetricAttachment_nonneg,
    kernel_symmetric := r.symmetricAttachment_symm,
    kernel_row_bound := fun _ hmp hc j =>
      (symmetricAttachment_row_bound hm hdegree hmp hc j).trans (by linarith only [hW]),
    class_equations := r.comparisonRhs_equation _ (classMass_pos_of_bootstrap hm hdegree hroot hfee hW),
    rhs_estimate := fun _ hmp hc => comparisonRhs_estimate hm hdegree hfee hfeelow hW hmp hc }

theorem actual_root_quantitative_local_bounds {r : PentagonRoots M}
    (hm : r.NearMinimum Pentagon.rootTolerance)
    (hdegree : ∀ x, 0 < M.vertexMass x → |M.centeredTotalRowFee x| ≤ Pentagon.defectScale)
    (hroot : ∀ j, 1/5-Pentagon.costGap-Pentagon.defectScale ≤ M.totalRowFee (r.vertex j))
    (hfee : M.fee .red+M.fee .blue ≤ 1/5)
    (hfeelow : 1/5-Pentagon.costGap ≤ M.fee .red+M.fee .blue)
    (hW : r.weightSum ≤ Pentagon.rootWeightBound) :
    (r.classDeviation+Pentagon.residualBudget r.classDeviation/Pentagon.badCharge)/2 < (4/1000:ℝ) ∧
      2*Pentagon.residualBudget r.classDeviation/Pentagon.replacementCharge < (57/1000000:ℝ) :=
  (comparisonData hm hdegree hroot hfee hfeelow hW).quantitative_local_bounds

end
end Jacobson.FiniteModel.PentagonRoots

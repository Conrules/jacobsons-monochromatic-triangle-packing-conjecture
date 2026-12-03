import Jacobson.EffectiveSupportFiniteRootKernel
import Jacobson.EffectiveSupportFiniteRootReplacementBudget
import Jacobson.PentagonBridge

namespace Jacobson.FiniteModel.PentagonRoots

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] {M : FiniteModel V}

theorem replace_attachmentTotal_sub (r : PentagonRoots M) (i : Fin 5) (x : V)
    (hx : 0 < M.vertexMass x) (hc : Pentagon.Clone (r.attachment x) i) (y : V) :
    (r.replace i x hx hc).attachmentTotal y-r.attachmentTotal y =
      M.weight y x-M.weight y (r.vertex i) := by
  have he (j : Fin 5) :
      M.weight y ((r.replace i x hx hc).vertex j)-M.weight y (r.vertex j) =
        if j=i then M.weight y x-M.weight y (r.vertex i) else 0 := by
    by_cases hj : j=i
    · subst j
      simp only [replace,Function.update_self,if_true]
    · simp only [replace,Function.update_of_ne hj,hj,if_false,sub_self]
  unfold attachmentTotal
  rw [← Finset.sum_sub_distrib]
  simp only [he,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem replace_attachmentResidual_sub (r : PentagonRoots M) (i : Fin 5) (x : V)
    (hx : 0 < M.vertexMass x) (hc : Pentagon.Clone (r.attachment x) i)
    (y : V) {j : Fin 5} (hji : j ≠ i) (κ v : ℝ) :
    (r.replace i x hx hc).attachmentResidual v y j-r.attachmentResidual κ y j =
      M.weight y x-M.weight y (r.vertex i)+(v-κ)/2 := by
  have he : (r.replace i x hx hc).vertex j = r.vertex j := by
    simp only [replace,Function.update_of_ne hji]
  unfold attachmentResidual
  rw [he]
  linarith only [r.replace_attachmentTotal_sub i x hx hc y]

noncomputable def otherClassMass (r : PentagonRoots M) (i : Fin 5) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, r.classMass j

theorem otherClassMass_eq (r : PentagonRoots M) (i : Fin 5) :
    r.otherClassMass i = 1-r.badMass-r.classMass i := by
  have h := Finset.sum_erase_add Finset.univ r.classMass (Finset.mem_univ i)
  rw [r.classMass_sum] at h
  unfold otherClassMass
  linarith only [h]

theorem otherClassMass_nonneg (r : PentagonRoots M) (i : Fin 5) : 0 ≤ r.otherClassMass i :=
  Finset.sum_nonneg fun _ _ => r.classMass_nonneg _

theorem otherClassMass_le (r : PentagonRoots M) (i : Fin 5) {m : ℝ} (hm : m ≤ r.classMass i) :
    r.otherClassMass i ≤ 1-m := by
  rw [r.otherClassMass_eq]
  linarith only [hm,r.badMass_nonneg]

private noncomputable def lostClassWeight (r s : PentagonRoots M) (j : Fin 5) (y : V) : ℝ :=
  if ∀ k, ¬ Pentagon.Clone (s.attachment y) k then r.classWeight j y else 0

private theorem lostWeight_sum_le_bad (r s : PentagonRoots M) (i : Fin 5) :
    (∑ j ∈ Finset.univ.erase i, ∑ y, lostClassWeight r s j y) ≤ s.badMass := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  by_cases hy : ∀ k, ¬ Pentagon.Clone (s.attachment y) k
  · have he (j : Fin 5) : lostClassWeight r s j y = r.classWeight j y := if_pos hy
    simp only [he,s.badWeight_eq_of_bad hy]
    have hsum := r.classWeight_sum_add_badWeight y
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.univ.erase i) (subset_univ _)
      (f := fun j => r.classWeight j y) (fun j _ _ => r.classWeight_nonneg j y)
    linarith only [hsum,hsub,r.badWeight_nonneg y]
  · have he (j : Fin 5) : lostClassWeight r s j y = 0 := if_neg hy
    simp only [he,Finset.sum_const_zero]
    exact s.badWeight_nonneg y

private theorem row_error_point {r : PentagonRoots M} {κ : ℝ} (hm : r.NearMinimum κ)
    (i : Fin 5) (x : V) (hx : 0 < M.vertexMass x) (hc : Pentagon.Clone (r.attachment x) i)
    (y : V) {j : Fin 5} (hji : j ≠ i) :
    let s := r.replacementRoot i x
    let v := r.replacementDefect x i+κ
    r.classWeight j y*|M.weight x y-M.weight (r.vertex i) y| ≤
      s.classWeight j y*s.attachmentResidual v y j+lostClassWeight r s j y+
      r.classWeight j y*r.attachmentResidual κ y j+
      r.classWeight j y*((v+κ)/2) := by
  classical
  let s := r.replacementRoot i x
  let v := r.replacementDefect x i+κ
  have hs : s.NearMinimum v := by
    unfold s
    rw [r.replacementRoot_eq i x hx hc]
    exact replace_nearMinimum hm i x hx hc
  have hv : 0 ≤ v := replacementDefect_add_nonneg hm i x hx hc
  have hκ := hm.tolerance_nonneg
  change r.classWeight j y*|M.weight x y-M.weight (r.vertex i) y| ≤
    s.classWeight j y*s.attachmentResidual v y j+lostClassWeight r s j y+
      r.classWeight j y*r.attachmentResidual κ y j+r.classWeight j y*((v+κ)/2)
  by_cases hy : 0 < M.vertexMass y
  · by_cases hOld : Pentagon.Clone (r.attachment y) j
    · have hr : r.classWeight j y = M.vertexMass y := if_pos hOld
      have hEr := residual_nonneg hm y hy hOld
      by_cases hNew : ∀ k, ¬ Pentagon.Clone (s.attachment y) k
      · have hL : lostClassWeight r s j y = r.classWeight j y := if_pos hNew
        rw [hL,s.classWeight_eq_zero_of_bad hNew,hr,zero_mul,zero_add]
        have hE : |M.weight x y-M.weight (r.vertex i) y| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith only [M.weight_le_one x y,M.weight_le_one (r.vertex i) y,
            M.weight_nonneg x y,M.weight_nonneg (r.vertex i) y]
        have h₁ := mul_le_mul_of_nonneg_left hE hy.le
        have h₂ := mul_nonneg hy.le hEr
        have h₃ := mul_nonneg hy.le (show 0 ≤ (v+κ)/2 by linarith only [hv,hκ])
        linarith only [h₁,h₂,h₃]
      · have hL : lostClassWeight r s j y = 0 := if_neg hNew
        have he : ∃ k, Pentagon.Clone (s.attachment y) k := by
          by_contra h
          exact hNew fun k hk => h ⟨k,hk⟩
        obtain ⟨k,hk⟩ := he
        have hk' : Pentagon.Clone ((r.replace i x hx hc).attachment y) k := by
          change Pentagon.Clone ((r.replacementRoot i x).attachment y) k at hk
          rwa [r.replacementRoot_eq i x hx hc] at hk
        have hjk : j=k := r.replace_good_class_unchanged i x hx hc y hOld hk'
        subst k
        have hmass : s.classWeight j y = M.vertexMass y := if_pos hk
        have hEs := residual_nonneg hs y hy hk
        have hdiff : s.attachmentResidual v y j-r.attachmentResidual κ y j =
            M.weight x y-M.weight (r.vertex i) y+(v-κ)/2 := by
          unfold s
          rw [r.replacementRoot_eq i x hx hc, r.replace_attachmentResidual_sub i x hx hc y hji κ v,
            M.weight_symm y x,M.weight_symm y (r.vertex i)]
        have he : |M.weight x y-M.weight (r.vertex i) y| ≤
            s.attachmentResidual v y j+r.attachmentResidual κ y j+(v+κ)/2 := by
          rw [abs_le]
          constructor <;> linarith only [hdiff,hEr,hEs,hv,hκ]
        rw [hL,hmass,hr,add_zero]
        simpa only [mul_add] using mul_le_mul_of_nonneg_left he hy.le
    · have hr : r.classWeight j y = 0 := if_neg hOld
      have hL : lostClassWeight r s j y = 0 := by simp [lostClassWeight,hr]
      rw [hL,hr,zero_mul,zero_mul,zero_mul,add_zero,add_zero,add_zero]
      by_cases hNew : Pentagon.Clone (s.attachment y) j
      · exact mul_nonneg (s.classWeight_nonneg j y) (residual_nonneg hs y hy hNew)
      · rw [show s.classWeight j y = 0 from if_neg hNew,zero_mul]
  · have hz := le_antisymm (le_of_not_gt hy) (M.vertexMass_nonneg y)
    have hr : r.classWeight j y = 0 := by simp [classWeight,hz]
    have hS : s.classWeight j y = 0 := by simp [classWeight,hz]
    have hL : lostClassWeight r s j y = 0 := by simp [lostClassWeight,hr]
    simp only [hr,hS,hL,zero_mul,add_zero,le_rfl]

noncomputable def conditionalRowError (r : PentagonRoots M) (i : Fin 5) (x : V) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ∑ y, r.classWeight j y*|M.weight x y-M.weight (r.vertex i) y|

private theorem conditionalRowError_bound {r : PentagonRoots M} {κ m : ℝ} (hm : r.NearMinimum κ)
    (hclass : ∀ i, m ≤ r.classMass i) (i : Fin 5) (x : V)
    (hx : 0 < M.vertexMass x) (hc : Pentagon.Clone (r.attachment x) i) :
    let s := r.replacementRoot i x
    let v := r.replacementDefect x i+κ
    r.conditionalRowError i x ≤ s.residualMass v+s.badMass+
      (∑ j ∈ Finset.univ.erase i, r.classResidual κ j)+(1-m)*v/2+κ/2 := by
  let s := r.replacementRoot i x
  let v := r.replacementDefect x i+κ
  have hs : s.NearMinimum v := by
    unfold s
    rw [r.replacementRoot_eq i x hx hc]
    exact replace_nearMinimum hm i x hx hc
  have hv : 0 ≤ v := replacementDefect_add_nonneg hm i x hx hc
  have hκ := hm.tolerance_nonneg
  have hRaw := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5)).erase i) fun j (hj : j ∈ _) =>
    Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun y _ =>
      row_error_point hm i x hx hc y (Finset.mem_erase.1 hj).1
  simp only [Finset.sum_add_distrib,← Finset.sum_mul] at hRaw
  change r.conditionalRowError i x ≤
    (∑ j ∈ Finset.univ.erase i, s.classResidual v j)+(∑ j ∈ Finset.univ.erase i, ∑ y, lostClassWeight r s j y)+
    (∑ j ∈ Finset.univ.erase i, r.classResidual κ j)+r.otherClassMass i*((v+κ)/2) at hRaw
  have hRes : (∑ j ∈ Finset.univ.erase i, s.classResidual v j) ≤ s.residualMass v :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => classResidual_nonneg hs j)
  have hLost := r.lostWeight_sum_le_bad s i
  have hCoeff := mul_le_mul_of_nonneg_right (r.otherClassMass_le i (hclass i)) hv
  have hm₁ := r.otherClassMass_le i (r.classMass_nonneg i)
  have hConst := mul_le_mul_of_nonneg_right hm₁ hκ
  change r.conditionalRowError i x ≤ _
  nlinarith only [hRaw,hRes,hLost,hCoeff,hConst]

/-- The ordered cross-class edge error from comparing each sampled row
to the root of the sampled vertex's class. -/
noncomputable def edgeRowError (r : PentagonRoots M) : ℝ :=
  ∑ i, ∑ x, r.classWeight i x*r.conditionalRowError i x

theorem edgeRowError_eq_double (r : PentagonRoots M) :
    r.edgeRowError = ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ x, ∑ y,
      r.classWeight i x*r.classWeight j y*|M.weight x y-M.weight (r.vertex i) y| := by
  unfold edgeRowError conditionalRowError
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

private theorem sum_without_self (f : Fin 5 → ℝ) (i : Fin 5) :
    (∑ j ∈ Finset.univ.erase i, f j) = ∑ j, if j=i then 0 else f j := by
  rw [← Finset.sum_erase_add Finset.univ (fun j => if j=i then 0 else f j) (Finset.mem_univ i)]
  simp only [if_true,add_zero]
  exact Finset.sum_congr rfl fun j hj => (if_neg (Finset.mem_erase.1 hj).1).symm

private theorem mixed_residual_sum (r : PentagonRoots M) (κ : ℝ) :
    (∑ i, r.classMass i*(∑ j ∈ Finset.univ.erase i, r.classResidual κ j)) =
      ∑ j, r.classResidual κ j*r.otherClassMass j := by
  unfold otherClassMass
  simp_rw [sum_without_self, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i=j <;> simp [h,Ne.symm,mul_comm]

theorem edgeRowError_le_replacement_means {r : PentagonRoots M} {κ m : ℝ}
    (hm : r.NearMinimum κ) (hclass : ∀ i, m ≤ r.classMass i) :
    r.edgeRowError ≤ r.replacementResidualMean κ+r.replacementBadMean+
      2*(1-m)*r.residualMass κ+κ/2 := by
  let v (i : Fin 5) (x : V) := r.replacementDefect x i+κ
  let Qold (i : Fin 5) := ∑ j ∈ Finset.univ.erase i, r.classResidual κ j
  have hRaw := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) fun i _ =>
    r.class_weighted_upper i (r.conditionalRowError i)
      (fun x => (r.replacementRoot i x).residualMass (v i x)+(r.replacementRoot i x).badMass+
        Qold i+(1-m)*v i x/2+κ/2)
      (fun x hx hc => conditionalRowError_bound hm hclass i x hx hc)
  have hExpansion : r.edgeRowError ≤ r.replacementResidualMean κ+r.replacementBadMean+
      (∑ i, r.classMass i*Qold i)+((1-m)/2)*(∑ i, ∑ x, r.classWeight i x*v i x)+
      (∑ i, r.classMass i)*(κ/2) := by
    have hf (i : Fin 5) (x : V) :
        r.classWeight i x*((r.replacementRoot i x).residualMass (v i x)+
          (r.replacementRoot i x).badMass+Qold i+(1-m)*v i x/2+κ/2) =
        r.classWeight i x*(r.replacementRoot i x).residualMass (v i x)+
          r.classWeight i x*(r.replacementRoot i x).badMass+
          r.classWeight i x*Qold i+((1-m)/2)*(r.classWeight i x*v i x)+r.classWeight i x*(κ/2) := by ring
    simp only [hf,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at hRaw
    exact hRaw
  have hOld : (∑ i, r.classMass i*Qold i) ≤ (1-m)*r.residualMass κ := by
    unfold Qold
    rw [r.mixed_residual_sum κ, residualMass, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [mul_comm (1-m)]
      exact mul_le_mul_of_nonneg_left (r.otherClassMass_le j (hclass j)) (classResidual_nonneg hm j)
  have hC : 0 ≤ 1-m := (r.otherClassMass_nonneg 0).trans (r.otherClassMass_le 0 (hclass 0))
  have hV := mul_le_mul_of_nonneg_left (r.weighted_defect_le_twice_residual κ)
    (div_nonneg hC (by norm_num : (0:ℝ) ≤ 2))
  have hMass : (∑ i, r.classMass i) ≤ 1 := by
    rw [r.classMass_sum]
    linarith only [r.badMass_nonneg]
  have hκ := mul_le_of_le_one_right (div_nonneg hm.tolerance_nonneg (by norm_num : (0:ℝ) ≤ 2)) hMass
  rw [mul_comm (κ/2)] at hκ
  change (1-m)/2*(∑ i, ∑ x, r.classWeight i x*v i x) ≤ _ at hV
  linarith only [hExpansion,hOld,hV,hκ]

theorem edgeRowError_bound {r : PentagonRoots M} {m : ℝ}
    (hm : r.NearMinimum Pentagon.rootTolerance)
    (hdegree : ∀ x, 0 < M.vertexMass x → |M.centeredTotalRowFee x| ≤ Pentagon.defectScale)
    (hfee : M.fee .red+M.fee .blue ≤ 1/5) (hW : r.weightSum ≤ Pentagon.rootWeightBound)
    (hclass : ∀ i, m ≤ r.classMass i) :
    r.edgeRowError ≤ Pentagon.rowErrorCoefficient m*Pentagon.residualBudget r.classDeviation+
      Pentagon.rootTolerance/2 := by
  let E := Pentagon.residualBudget r.classDeviation
  have hC₀ : 0 < Pentagon.replacementCharge := by
    norm_num [Pentagon.replacementCharge,Pentagon.rootWeightBound,Pentagon.defectScale,Pentagon.rootTolerance]
  have hC₁ : Pentagon.replacementCharge ≤ 1 := by
    norm_num [Pentagon.replacementCharge,Pentagon.rootWeightBound,Pentagon.defectScale,Pentagon.rootTolerance]
  have hc : 0 ≤ 3*Pentagon.badCharge-5*Pentagon.defectScale := by
    norm_num [Pentagon.badCharge,Pentagon.rootWeightBound,Pentagon.defectScale,Pentagon.rootTolerance]
  have hAfter := integrated_replacement_residual_budget hm hdegree hfee hW
  have hi : r.replacementResidualMean Pentagon.rootTolerance+
      Pentagon.replacementCharge*r.replacementBadMean ≤ 4*E := by
    exact hAfter.trans (sub_le_self _ (mul_nonneg hc r.badMass_nonneg))
  have hmix := Pentagon.budget_with_larger_bad_charge _ _ _ (4*E) 1
    (replacementResidualMean_nonneg hm) hC₀ hC₁ hi
  have hQ := residual_budget_for_bootstrap hm hdegree hfee hW
  have hBadCharge : 0 ≤ Pentagon.badCharge := by
    norm_num [Pentagon.badCharge,Pentagon.rootWeightBound,Pentagon.defectScale,Pentagon.rootTolerance]
  have hQe : r.residualMass Pentagon.rootTolerance ≤ E := by
    have hb := mul_nonneg hBadCharge r.badMass_nonneg
    change _ ≤ E at hQ
    linarith only [hQ,hb]
  have hC : 0 ≤ 1-m := (r.otherClassMass_nonneg 0).trans (r.otherClassMass_le 0 (hclass 0))
  have hqe := mul_le_mul_of_nonneg_left hQe (show 0 ≤ 2*(1-m) by positivity)
  have hErr := edgeRowError_le_replacement_means hm hclass
  unfold Pentagon.rowErrorCoefficient
  change r.edgeRowError ≤ (4/Pentagon.replacementCharge+2*(1-m))*E+Pentagon.rootTolerance/2
  simp only [one_mul,div_eq_mul_inv] at hmix ⊢
  linarith only [hErr,hqe,hmix]

noncomputable def conditionalWrongGoodMass (r : PentagonRoots M) (i : Fin 5) (x : V) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ∑ y, r.classWeight j y*
    (if asBool (M.color x y) ≠ Pentagon.red i j then 1 else 0)

noncomputable def wrongGoodOrderedMass (r : PentagonRoots M) : ℝ :=
  ∑ i, ∑ x, r.classWeight i x*r.conditionalWrongGoodMass i x

theorem wrongGoodOrderedMass_le_replacementBadMean (r : PentagonRoots M) :
    r.wrongGoodOrderedMass ≤ r.replacementBadMean := by
  apply Finset.sum_le_sum
  intro i _
  apply r.class_weighted_upper i
  intro x hx hc
  let s := r.replacementRoot i x
  have hs : s = r.replace i x hx hc := r.replacementRoot_eq i x hx hc
  apply (r.lostWeight_sum_le_bad s i).trans'
  apply Finset.sum_le_sum
  intro j hj
  have hij := (Finset.mem_erase.1 hj).1.symm
  apply Finset.sum_le_sum
  intro y _
  by_cases hcol : asBool (M.color x y) ≠ Pentagon.red i j
  · by_cases hy : Pentagon.Clone (r.attachment y) j
    · have hcol' : asBool (M.color y x) ≠ Pentagon.red j i := by
        rw [M.color_symm y x,Pentagon.red_symmetric j i]
        exact hcol
      have hbad : ∀ k, ¬ Pentagon.Clone (s.attachment y) k := by
        rw [hs]
        exact r.replace_wrong_cross_bad i x hx hc y hy hij hcol'
      rw [if_pos hcol, mul_one,show lostClassWeight r s j y = r.classWeight j y from if_pos hbad]
    · rw [show r.classWeight j y = 0 from if_neg hy,zero_mul]
      simp [lostClassWeight,show r.classWeight j y = 0 from if_neg hy]
  · rw [if_neg hcol,mul_zero]
    unfold lostClassWeight
    split <;> first | exact r.classWeight_nonneg j y | exact le_rfl

theorem wrongGood_unordered_bound {r : PentagonRoots M}
    (hm : r.NearMinimum Pentagon.rootTolerance)
    (hdegree : ∀ x, 0 < M.vertexMass x → |M.centeredTotalRowFee x| ≤ Pentagon.defectScale)
    (hfee : M.fee .red+M.fee .blue ≤ 1/5) (hW : r.weightSum ≤ Pentagon.rootWeightBound) :
    r.wrongGoodOrderedMass/2 ≤
      (4*Pentagon.residualBudget r.classDeviation-(3*Pentagon.badCharge-5*Pentagon.defectScale)*r.badMass)/
        (2*Pentagon.replacementCharge) := by
  have hi := integrated_replacement_residual_budget hm hdegree hfee hW
  have hR := replacementResidualMean_nonneg hm
  have hc : 0 < Pentagon.replacementCharge := by
    norm_num [Pentagon.replacementCharge,Pentagon.rootWeightBound,Pentagon.defectScale,Pentagon.rootTolerance]
  apply (le_div_iff₀ (by positivity : 0 < 2*Pentagon.replacementCharge)).2
  have hmB := mul_le_mul_of_nonneg_left r.wrongGoodOrderedMass_le_replacementBadMean hc.le
  linarith only [hi,hR,hmB]

#print axioms replace_attachmentResidual_sub
#print axioms edgeRowError_bound
#print axioms wrongGood_unordered_bound

end Jacobson.FiniteModel.PentagonRoots

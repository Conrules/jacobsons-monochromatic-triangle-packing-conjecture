import Jacobson.EffectiveSupportFiniteRootBudget
import Jacobson.PentagonAlgebra

namespace Jacobson.FiniteModel.PentagonRoots

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] {M : FiniteModel V}

theorem classWeight_eq_of_clone (r : PentagonRoots M) {i : Fin 5} {x : V}
    (hc : Pentagon.Clone (r.attachment x) i) (j : Fin 5) :
    r.classWeight j x = if j=i then M.vertexMass x else 0 := by
  by_cases h : j=i
  · subst j
    simp only [classWeight,if_pos hc,if_true]
  · have hn : ¬ Pentagon.Clone (r.attachment x) j := fun h' =>
      h (Pentagon.clone_unique _ _ _ h' hc)
    simp only [classWeight,if_neg hn,if_neg h]

theorem badWeight_eq_zero_of_clone (r : PentagonRoots M) {i : Fin 5} {x : V}
    (hc : Pentagon.Clone (r.attachment x) i) : r.badWeight x = 0 :=
  if_neg (fun h => h i hc)

theorem classWeight_eq_zero_of_bad (r : PentagonRoots M) {x : V}
    (hbad : ∀ i, ¬ Pentagon.Clone (r.attachment x) i) (j : Fin 5) :
    r.classWeight j x = 0 := if_neg (hbad j)

theorem badWeight_eq_of_bad (r : PentagonRoots M) {x : V}
    (hbad : ∀ i, ¬ Pentagon.Clone (r.attachment x) i) : r.badWeight x = M.vertexMass x :=
  if_pos hbad

theorem classWeight_sub_abs_sum_le_replace (r : PentagonRoots M) (i : Fin 5) (x : V)
    (hx : 0 < M.vertexMass x) (hc : Pentagon.Clone (r.attachment x) i) (y : V) :
    (∑ j, |(r.replace i x hx hc).classWeight j y-r.classWeight j y|) ≤
      r.badWeight y+(r.replace i x hx hc).badWeight y := by
  classical
  let s := r.replace i x hx hc
  by_cases hOld : ∃ j, Pentagon.Clone (r.attachment y) j
  · obtain ⟨a,ha⟩ := hOld
    have hbr := r.badWeight_eq_zero_of_clone ha
    by_cases hNew : ∃ j, Pentagon.Clone (s.attachment y) j
    · obtain ⟨b,hb⟩ := hNew
      have he : a=b := r.replace_good_class_unchanged i x hx hc y ha hb
      subst b
      have hbs := s.badWeight_eq_zero_of_clone hb
      change (∑ j, |s.classWeight j y-r.classWeight j y|) ≤ r.badWeight y+s.badWeight y
      simp only [r.classWeight_eq_of_clone ha,s.classWeight_eq_of_clone hb,hbr,hbs,
        sub_self,abs_zero,Finset.sum_const_zero,add_zero,le_rfl]
    · have hb (j : Fin 5) : ¬ Pentagon.Clone (s.attachment y) j := fun hj => hNew ⟨j,hj⟩
      have hr := r.classWeight_sum_add_badWeight y
      rw [hbr,add_zero] at hr
      change (∑ j, |s.classWeight j y-r.classWeight j y|) ≤ r.badWeight y+s.badWeight y
      simp only [s.classWeight_eq_zero_of_bad hb,zero_sub,abs_neg,abs_of_nonneg (r.classWeight_nonneg _ _),
        s.badWeight_eq_of_bad hb,hbr,zero_add,hr,le_rfl]
  · have hr (j : Fin 5) : ¬ Pentagon.Clone (r.attachment y) j := fun hj => hOld ⟨j,hj⟩
    have hbr := r.badWeight_eq_of_bad hr
    have hs := s.classWeight_sum_add_badWeight y
    change (∑ j, |s.classWeight j y-r.classWeight j y|) ≤ r.badWeight y+s.badWeight y
    simp only [r.classWeight_eq_zero_of_bad hr,sub_zero,abs_of_nonneg (s.classWeight_nonneg _ _),hbr]
    linarith only [hs,s.badWeight_nonneg y]

theorem classDeviation_replace_le (r : PentagonRoots M) (i : Fin 5) (x : V)
    (hx : 0 < M.vertexMass x) (hc : Pentagon.Clone (r.attachment x) i) :
    (r.replace i x hx hc).classDeviation ≤ r.classDeviation+r.badMass+(r.replace i x hx hc).badMass := by
  let s := r.replace i x hx hc
  have hDiff : (∑ j, |s.classMass j-r.classMass j|) ≤ r.badMass+s.badMass := by
    calc
      _ ≤ ∑ j, ∑ y, |s.classWeight j y-r.classWeight j y| := by
        apply Finset.sum_le_sum
        intro j _
        rw [classMass,classMass,← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y, ∑ j, |s.classWeight j y-r.classWeight j y| := Finset.sum_comm
      _ ≤ ∑ y, (r.badWeight y+s.badWeight y) :=
        Finset.sum_le_sum fun y _ => r.classWeight_sub_abs_sum_le_replace i x hx hc y
      _ = _ := by simp only [Finset.sum_add_distrib,badMass]
  have hTriangle := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ (Finset.univ : Finset (Fin 5))) =>
    abs_sub_le (s.classMass j) (r.classMass j) (1/5)
  have hA : (∑ j, |s.classMass j-1/5|) ≤ (∑ j, |s.classMass j-r.classMass j|)+(∑ j, |r.classMass j-1/5|) := by
    simpa only [Finset.sum_add_distrib] using hTriangle
  unfold classDeviation
  change (∑ j, |s.classMass j-1/5|) ≤ (∑ j, |r.classMass j-1/5|)+r.badMass+s.badMass
  linarith only [hA,hDiff]

/-- The new root tuple uses the same finite probability space. At an
invalid replacement index it simply returns the original tuple. -/
noncomputable def replacementRoot (r : PentagonRoots M) (i : Fin 5) (x : V) : PentagonRoots M :=
  if hx : 0 < M.vertexMass x then
    if hc : Pentagon.Clone (r.attachment x) i then r.replace i x hx hc else r
  else r

theorem replacementRoot_eq (r : PentagonRoots M) (i : Fin 5) (x : V)
    (hx : 0 < M.vertexMass x) (hc : Pentagon.Clone (r.attachment x) i) :
    r.replacementRoot i x = r.replace i x hx hc := by
  simp only [replacementRoot,dif_pos hx,dif_pos hc]

theorem replacement_residual_budget {r : PentagonRoots M}
    (hm : r.NearMinimum Pentagon.rootTolerance)
    (hdegree : ∀ x, 0 < M.vertexMass x → |M.centeredTotalRowFee x| ≤ Pentagon.defectScale)
    (hfee : M.fee .red+M.fee .blue ≤ 1/5) (hW : r.weightSum ≤ Pentagon.rootWeightBound)
    (i : Fin 5) (x : V) (hx : 0 < M.vertexMass x) (hc : Pentagon.Clone (r.attachment x) i) :
    let s := r.replacementRoot i x
    let v := r.replacementDefect x i+Pentagon.rootTolerance
    s.residualMass v+Pentagon.replacementCharge*s.badMass ≤
      Pentagon.residualBudget r.classDeviation+5*Pentagon.defectScale*r.badMass+3*v/2 := by
  let s := r.replace i x hx hc
  let v := r.replacementDefect x i+Pentagon.rootTolerance
  have hv : 0 ≤ v := replacementDefect_add_nonneg hm i x hx hc
  have hs : s.NearMinimum v := replace_nearMinimum hm i x hx hc
  have hBudget := residual_budget hs hdegree hfee
  have hMass := r.classDeviation_replace_le i x hx hc
  have hW' : s.weightSum ≤ Pentagon.rootWeightBound+20*Pentagon.defectScale+v := by
    have h := r.replace_weight_le i x hx hc (center := M.fee .red+M.fee .blue)
      (d := Pentagon.defectScale) hdegree
    have hκ : 0 ≤ Pentagon.rootTolerance := hm.tolerance_nonneg
    change s.weightSum ≤ _ at h
    unfold v
    linarith only [h,hW,hκ]
  have h := Pentagon.second_replacement_budget (s.residualMass v) s.badMass s.weightSum
    Pentagon.rootWeightBound Pentagon.defectScale r.classDeviation s.classDeviation v r.badMass
    Pentagon.replacementCharge s.badMass_nonneg s.badMass_le_one hv hMass hW'
    (by norm_num [Pentagon.defectScale]) hBudget rfl
  change (r.replacementRoot i x).residualMass v+Pentagon.replacementCharge*(r.replacementRoot i x).badMass ≤ _
  rw [r.replacementRoot_eq i x hx hc]
  unfold Pentagon.residualBudget
  linarith only [h,hm.tolerance_nonneg]

noncomputable def replacementBadMean (r : PentagonRoots M) : ℝ :=
  ∑ i, ∑ x, r.classWeight i x*(r.replacementRoot i x).badMass

noncomputable def replacementResidualMean (r : PentagonRoots M) (κ : ℝ) : ℝ :=
  ∑ i, ∑ x, r.classWeight i x*(r.replacementRoot i x).residualMass (r.replacementDefect x i+κ)

theorem replacementBadMean_nonneg (r : PentagonRoots M) : 0 ≤ r.replacementBadMean :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ =>
    mul_nonneg (r.classWeight_nonneg i x) (r.replacementRoot i x).badMass_nonneg

theorem replacementResidualMean_nonneg {r : PentagonRoots M} {κ : ℝ} (hm : r.NearMinimum κ) :
    0 ≤ r.replacementResidualMean κ := by
  apply Finset.sum_nonneg
  intro i _
  have h := r.class_weighted_upper i (fun _ => 0)
    (fun x => (r.replacementRoot i x).residualMass (r.replacementDefect x i+κ))
    (fun x hx hc => by
      rw [r.replacementRoot_eq i x hx hc]
      exact residualMass_nonneg (replace_nearMinimum hm i x hx hc))
  simpa only [mul_zero,Finset.sum_const_zero] using h

theorem integrated_replacement_residual_budget {r : PentagonRoots M}
    (hm : r.NearMinimum Pentagon.rootTolerance)
    (hdegree : ∀ x, 0 < M.vertexMass x → |M.centeredTotalRowFee x| ≤ Pentagon.defectScale)
    (hfee : M.fee .red+M.fee .blue ≤ 1/5) (hW : r.weightSum ≤ Pentagon.rootWeightBound) :
    r.replacementResidualMean Pentagon.rootTolerance+Pentagon.replacementCharge*r.replacementBadMean ≤
      4*Pentagon.residualBudget r.classDeviation-(3*Pentagon.badCharge-5*Pentagon.defectScale)*r.badMass := by
  let Q := r.residualMass Pentagon.rootTolerance
  let v (x : V) (i : Fin 5) := r.replacementDefect x i+Pentagon.rootTolerance
  let eps := Pentagon.residualBudget r.classDeviation
  let base := eps+5*Pentagon.defectScale*r.badMass
  let A := r.replacementResidualMean Pentagon.rootTolerance+Pentagon.replacementCharge*r.replacementBadMean
  have hn : 0 ≤ base := by
    have hM : 0 ≤ r.classDeviation := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hd : 0 ≤ Pentagon.defectScale := by norm_num [Pentagon.defectScale]
    have hκ := hm.tolerance_nonneg
    have hm' : 0 ≤ 5*Pentagon.defectScale := mul_nonneg (by norm_num) hd
    exact add_nonneg (add_nonneg (mul_nonneg hm' hM) (div_nonneg hκ (by norm_num)))
      (mul_nonneg hm' r.badMass_nonneg)
  have hRaw := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) fun i _ =>
    r.class_weighted_upper i (fun x =>
      (r.replacementRoot i x).residualMass (v x i)+Pentagon.replacementCharge*(r.replacementRoot i x).badMass)
      (fun x => base+3*v x i/2)
      (fun x hx hc => replacement_residual_budget hm hdegree hfee hW i x hx hc)
  have hI : A ≤ base*(1-r.badMass)+3/2*(∑ i, ∑ x, r.classWeight i x*v x i) := by
    have hL (i : Fin 5) (x : V) :
        r.classWeight i x*((r.replacementRoot i x).residualMass (v x i)+
          Pentagon.replacementCharge*(r.replacementRoot i x).badMass) =
        r.classWeight i x*(r.replacementRoot i x).residualMass (v x i)+
          Pentagon.replacementCharge*(r.classWeight i x*(r.replacementRoot i x).badMass) := by ring
    have hR (i : Fin 5) (x : V) :
        r.classWeight i x*(base+3*v x i/2) =
          r.classWeight i x*base+3/2*(r.classWeight i x*v x i) := by ring
    simp only [hL,hR,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at hRaw
    change A ≤ (∑ i, r.classMass i)*base+3/2*(∑ i, ∑ x, r.classWeight i x*v x i) at hRaw
    rw [r.classMass_sum,mul_comm (1-r.badMass)] at hRaw
    exact hRaw
  have hV : (∑ i, ∑ x, r.classWeight i x*v x i) ≤ 2*Q :=
    r.weighted_defect_le_twice_residual Pentagon.rootTolerance
  have hbase : base*(1-r.badMass) ≤ base :=
    mul_le_of_le_one_right hn (by linarith only [r.badMass_nonneg])
  have hsum : A ≤ eps+5*Pentagon.defectScale*r.badMass+3*Q := by
    unfold base at hbase
    linarith only [hI,hV,hbase]
  exact Pentagon.integrated_replacement_budget A eps Q Pentagon.badCharge Pentagon.defectScale r.badMass hsum
    (residual_budget_for_bootstrap hm hdegree hfee hW)

#print axioms classDeviation_replace_le
#print axioms replacement_residual_budget
#print axioms integrated_replacement_residual_budget

end Jacobson.FiniteModel.PentagonRoots

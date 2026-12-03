import Jacobson.EffectiveSupportFiniteRootPartners
import Jacobson.PentagonAveraging
import Jacobson.PentagonMass
import Jacobson.PentagonBootstrap

namespace Jacobson.FiniteModel.PentagonRoots

open Finset FlagSampling
open scoped BigOperators

variable {V : Type} [Fintype V] {M : FiniteModel V}

noncomputable def classWeight (r : PentagonRoots M) (i : Fin 5) (x : V) : ℝ :=
  if Pentagon.Clone (r.attachment x) i then M.vertexMass x else 0

noncomputable def badWeight (r : PentagonRoots M) (x : V) : ℝ :=
  if ∀ i, ¬ Pentagon.Clone (r.attachment x) i then M.vertexMass x else 0

theorem classWeight_nonneg (r : PentagonRoots M) (i : Fin 5) (x : V) :
    0 ≤ r.classWeight i x := by
  unfold classWeight
  split <;> first | exact M.vertexMass_nonneg x | exact le_rfl

theorem badWeight_nonneg (r : PentagonRoots M) (x : V) : 0 ≤ r.badWeight x := by
  unfold badWeight
  split <;> first | exact M.vertexMass_nonneg x | exact le_rfl

theorem classWeight_sum_add_badWeight (r : PentagonRoots M) (x : V) :
    (∑ i, r.classWeight i x)+r.badWeight x = M.vertexMass x := by
  classical
  by_cases hx : ∃ i, Pentagon.Clone (r.attachment x) i
  · obtain ⟨i,hi⟩ := hx
    have hb : ¬ (∀ j, ¬ Pentagon.Clone (r.attachment x) j) := fun hn => hn i hi
    have hsum : (∑ j, r.classWeight j x) = r.classWeight i x := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        exact if_neg (fun hj => hji (Pentagon.clone_unique _ _ _ hj hi))
      · intro hi'
        exact (hi' (Finset.mem_univ _)).elim
    rw [hsum]
    simp [classWeight,badWeight,hi,hb]
  · have hb : ∀ j, ¬ Pentagon.Clone (r.attachment x) j := fun j hj => hx ⟨j,hj⟩
    simp [classWeight,badWeight,hb]

theorem mean_partition (r : PentagonRoots M) (f : V → ℝ) :
    (∑ i, ∑ x, r.classWeight i x*f x)+(∑ x, r.badWeight x*f x) =
      expect M.vertexMass f := by
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  unfold FlagSampling.expect
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_mul,← add_mul,r.classWeight_sum_add_badWeight]

noncomputable def classMass (r : PentagonRoots M) (i : Fin 5) : ℝ :=
  ∑ x, r.classWeight i x

noncomputable def badMass (r : PentagonRoots M) : ℝ := ∑ x, r.badWeight x

noncomputable def classDeviation (r : PentagonRoots M) : ℝ := ∑ i, |r.classMass i-1/5|

theorem classMass_nonneg (r : PentagonRoots M) (i : Fin 5) : 0 ≤ r.classMass i :=
  Finset.sum_nonneg fun x _ => r.classWeight_nonneg i x

theorem badMass_nonneg (r : PentagonRoots M) : 0 ≤ r.badMass :=
  Finset.sum_nonneg fun x _ => r.badWeight_nonneg x

theorem classMass_sum (r : PentagonRoots M) : ∑ i, r.classMass i = 1-r.badMass := by
  have h := r.mean_partition (fun _ => 1)
  simp only [mul_one,FlagSampling.expect,M.vertexMass_total] at h
  change (∑ i, r.classMass i)+r.badMass = 1 at h
  linarith only [h]

theorem badMass_le_one (r : PentagonRoots M) : r.badMass ≤ 1 := by
  have hs := Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset (Fin 5))) => r.classMass_nonneg i
  rw [r.classMass_sum] at hs
  linarith only [hs]

theorem bad_weighted_lower (r : PentagonRoots M) (f : V → ℝ) (a : ℝ)
    (h : ∀ x, 0 < M.vertexMass x → (∀ i, ¬ Pentagon.Clone (r.attachment x) i) → a ≤ f x) :
    a*r.badMass ≤ ∑ x, r.badWeight x*f x := by
  simp only [badMass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : 0 < M.vertexMass x
  · by_cases hb : ∀ i, ¬ Pentagon.Clone (r.attachment x) i
    · have he : r.badWeight x = M.vertexMass x := if_pos hb
      rw [he,mul_comm a]
      exact mul_le_mul_of_nonneg_left (h x hx hb) hx.le
    · simp [badWeight,hb]
  · have hz := le_antisymm (le_of_not_gt hx) (M.vertexMass_nonneg x)
    simp [badWeight,hz]

theorem class_weighted_upper (r : PentagonRoots M) (i : Fin 5) (f g : V → ℝ)
    (h : ∀ x, 0 < M.vertexMass x → Pentagon.Clone (r.attachment x) i → f x ≤ g x) :
    (∑ x, r.classWeight i x*f x) ≤ ∑ x, r.classWeight i x*g x := by
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : 0 < M.vertexMass x
  · by_cases hc : Pentagon.Clone (r.attachment x) i
    · simpa only [classWeight,hc,if_true] using mul_le_mul_of_nonneg_left (h x hx hc) hx.le
    · simp [classWeight,hc]
  · have hz := le_antisymm (le_of_not_gt hx) (M.vertexMass_nonneg x)
    simp [classWeight,hz]

noncomputable def classResidual (r : PentagonRoots M) (κ : ℝ) (i : Fin 5) : ℝ :=
  ∑ x, r.classWeight i x*r.attachmentResidual κ x i

noncomputable def residualMass (r : PentagonRoots M) (κ : ℝ) : ℝ := ∑ i, r.classResidual κ i

theorem classResidual_nonneg {r : PentagonRoots M} {κ : ℝ} (hm : r.NearMinimum κ) (i : Fin 5) :
    0 ≤ r.classResidual κ i := by
  simpa only [classResidual,mul_zero,Finset.sum_const_zero] using
    r.class_weighted_upper i (fun _ => 0) (fun x => r.attachmentResidual κ x i)
      (fun x hx hc => residual_nonneg hm x hx hc)

theorem residualMass_nonneg {r : PentagonRoots M} {κ : ℝ} (hm : r.NearMinimum κ) :
    0 ≤ r.residualMass κ :=
  Finset.sum_nonneg fun i _ => classResidual_nonneg hm i

theorem weighted_defect_le_twice_residual (r : PentagonRoots M) (κ : ℝ) :
    (∑ i, ∑ x, r.classWeight i x*(r.replacementDefect x i+κ)) ≤ 2*r.residualMass κ := by
  rw [residualMass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := r.class_weighted_upper i (fun x => r.replacementDefect x i+κ)
    (fun x => 2*r.attachmentResidual κ x i) (fun x _ hc => r.defect_le_twice_residual x hc κ)
  simpa only [classResidual,Finset.mul_sum,mul_left_comm] using h

/-- The finite weighted form of the first degree-corrected replacement
budget. The exact mean-zero quantity is centered by the sum of the two
finite fees, so those fees can differ. -/
theorem residual_budget {r : PentagonRoots M} {κ d : ℝ} (hm : r.NearMinimum κ)
    (hdegree : ∀ x, 0 < M.vertexMass x → |M.centeredTotalRowFee x| ≤ d)
    (hfee : M.fee .red+M.fee .blue ≤ 1/5) :
    r.residualMass κ+(1-r.weightSum-5*d)*r.badMass ≤ 5*d*r.classDeviation+κ/2 := by
  let S := r.attachmentTotal
  let u := M.centeredTotalRowFee
  let t := (M.fee .red+M.fee .blue)/2
  let u₀ (i : Fin 5) := u (r.vertex i)
  let Q := r.residualMass κ
  let a := r.classMass
  let b := r.badMass
  let Sgood := ∑ i, ∑ x, r.classWeight i x*S x
  let Sbad := ∑ x, r.badWeight x*S x
  let Ugood := ∑ i, ∑ x, r.classWeight i x*u x
  let Ubad := ∑ x, r.badWeight x*u x
  have hu : Ugood+Ubad = 0 := (r.mean_partition u).trans M.expect_centeredTotalRowFee
  have hS : Sgood+Sbad = 10*t+∑ i, u₀ i := by
    calc
      _ = expect M.vertexMass S := r.mean_partition S
      _ = ∑ i, M.totalRowFee (r.vertex i) := M.expect_root_weight_sum r.vertex
      _ = _ := by
        have he (i : Fin 5) : M.totalRowFee (r.vertex i) = 2*t+u₀ i := by
          dsimp [t,u₀,u,centeredTotalRowFee]
          ring
        simp only [he,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        ring
  have hQ : Q = Sgood-(1-b)+5*Ugood-5*(∑ i, a i*u₀ i)+κ/2*(1-b) := by
    have he := Pentagon.mean_corrected_defect r.classWeight (fun _ => S) (fun _ => u) u₀ κ
    change Q = Sgood-(∑ i, a i)+5*Ugood-5*(∑ i, a i*u₀ i)+κ/2*(∑ i, a i) at he
    simpa only [a,r.classMass_sum] using he
  have hSbad : (2-r.weightSum)*b ≤ Sbad :=
    r.bad_weighted_lower S (2-r.weightSum) (fun x _ hx => r.bad_attachment_lower x hx)
  have hUbad : -d*b ≤ Ubad :=
    r.bad_weighted_lower u (-d) (fun x hx _ => (abs_le.mp (hdegree x hx)).1)
  have hraw := Pentagon.mean_budget_from_decomposition Q Sgood Sbad Ugood Ubad b t κ d
    r.weightSum (∑ i, u₀ i) (∑ i, a i*u₀ i)
    hS hu hQ hSbad hUbad r.badMass_nonneg hm.tolerance_nonneg
  have hcov := Pentagon.centered_root_covariance a u₀
  apply Pentagon.first_replacement_budget a u₀ Q b r.weightSum d t κ
    (fun i => hdegree _ (r.positive i)) (by dsimp [t]; linarith only [hfee])
  linarith only [hraw,hcov]

theorem residual_budget_for_bootstrap {r : PentagonRoots M}
    (hm : r.NearMinimum Pentagon.rootTolerance)
    (hdegree : ∀ x, 0 < M.vertexMass x → |M.centeredTotalRowFee x| ≤ Pentagon.defectScale)
    (hfee : M.fee .red+M.fee .blue ≤ 1/5)
    (hW : r.weightSum ≤ Pentagon.rootWeightBound) :
    r.residualMass Pentagon.rootTolerance+Pentagon.badCharge*r.badMass ≤
      Pentagon.residualBudget r.classDeviation := by
  have h := residual_budget hm hdegree hfee
  have hw := mul_le_mul_of_nonneg_right hW r.badMass_nonneg
  unfold Pentagon.badCharge Pentagon.residualBudget
  linarith only [h,hw]

#print axioms mean_partition
#print axioms residual_budget
#print axioms residual_budget_for_bootstrap

end Jacobson.FiniteModel.PentagonRoots

import Jacobson.EffectiveSupportFiniteRootReassignment
import Jacobson.PentagonPartitionBounds

namespace Jacobson.FiniteModel.PentagonRoots

open scoped BigOperators

variable {V : Type} [Fintype V] {M : FiniteModel V}

/-- The quantitative bootstrap bounds transfer to an actual partition
of the same finite weighted model after the bad points are reassigned. -/
theorem exists_near_pentagon_partition {r : PentagonRoots M}
    (hm : r.NearMinimum Pentagon.rootTolerance)
    (hdegree : ∀ x, 0 < M.vertexMass x → |M.centeredTotalRowFee x| ≤ Pentagon.defectScale)
    (hfee : M.fee .red+M.fee .blue ≤ 1/5) (hW : r.weightSum ≤ Pentagon.rootWeightBound)
    (hSize : (r.classDeviation+Pentagon.residualBudget r.classDeviation/Pentagon.badCharge)/2 < 4/1000)
    (hWrong : 2*Pentagon.residualBudget r.classDeviation/Pentagon.replacementCharge < 57/1000000) :
    ∃ label : V → Fin 5, (∀ i, |M.partMass label i-1/5| < 4/1000) ∧
      M.wrongCrossMass label < 57/1000000 := by
  obtain ⟨label,added,hAdded,hAddedSum,hMass,hCross⟩ := r.exists_reassigned_partition
  refine ⟨label,fun i => ?_,?_⟩
  · have hB : r.badMass ≤ Pentagon.residualBudget r.classDeviation/Pentagon.badCharge := by
      have hC : 0 < Pentagon.badCharge := by
        norm_num [Pentagon.badCharge,Pentagon.rootWeightBound,Pentagon.defectScale,Pentagon.rootTolerance]
      apply (le_div_iff₀ hC).2
      have hb := residual_budget_for_bootstrap hm hdegree hfee hW
      linarith only [hb,residualMass_nonneg hm]
    have hA : added i ≤ r.badMass := by
      have h := Finset.single_le_sum (s := Finset.univ) (fun j _ => hAdded j) (Finset.mem_univ i)
      rwa [hAddedSum] at h
    have hsum : ∑ j, (r.classMass j-(1/5:ℝ)) = -r.badMass := by
      rw [Finset.sum_sub_distrib,r.classMass_sum]
      simp
    have h := Pentagon.coordinate_from_l1 (fun j => r.classMass j-1/5) r.badMass hsum i
    change -(r.classDeviation+r.badMass)/2 ≤ r.classMass i-1/5 ∧
      r.classMass i-1/5 ≤ (r.classDeviation-r.badMass)/2 at h
    rw [hMass,abs_lt]
    constructor <;> linarith only [h.1,h.2,hAdded i,hA,hB,hSize]
  · have hG := wrongGood_unordered_bound hm hdegree hfee hW
    have hC : 0 < Pentagon.replacementCharge := by
      norm_num [Pentagon.replacementCharge,Pentagon.rootWeightBound,Pentagon.defectScale,Pentagon.rootTolerance]
    have hGeom : Pentagon.replacementCharge ≤ 3*Pentagon.badCharge-5*Pentagon.defectScale := by
      norm_num [Pentagon.replacementCharge,Pentagon.badCharge,Pentagon.rootWeightBound,
        Pentagon.defectScale,Pentagon.rootTolerance]
    have hBudget := Pentagon.reassignment_wrong_bound (Pentagon.residualBudget r.classDeviation)
      Pentagon.badCharge Pentagon.replacementCharge Pentagon.defectScale r.badMass
      r.badMass_nonneg r.badMass_le_one hC hGeom
    have hSum : M.wrongCrossMass label ≤ 2*Pentagon.residualBudget r.classDeviation/Pentagon.replacementCharge := by
      linarith only [hCross,hG,hBudget]
    exact hSum.trans_lt hWrong

#print axioms exists_near_pentagon_partition

end Jacobson.FiniteModel.PentagonRoots

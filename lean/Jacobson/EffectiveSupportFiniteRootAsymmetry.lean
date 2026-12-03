import Jacobson.EffectiveSupportFiniteRootRowError

namespace Jacobson.FiniteModel.PentagonRoots

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] {M : FiniteModel V}

private noncomputable def classPairWeight (r : PentagonRoots M) (i j : Fin 5) : ℝ :=
  ∑ x, ∑ y, r.classWeight i x*r.classWeight j y*M.weight x y

private theorem classPairWeight_symm (r : PentagonRoots M) (i j : Fin 5) :
    r.classPairWeight i j = r.classPairWeight j i := by
  unfold classPairWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  rw [M.weight_symm x y,mul_comm (r.classWeight i x) (r.classWeight j y)]

private noncomputable def directedEdgeRowError (r : PentagonRoots M) (i j : Fin 5) : ℝ :=
  if i=j then 0 else ∑ x, ∑ y,
    r.classWeight i x*r.classWeight j y*|M.weight x y-M.weight (r.vertex i) y|

private theorem classPairWeight_near_root (r : PentagonRoots M) {i j : Fin 5} (hij : i ≠ j) :
    |r.classPairWeight i j-r.classMass i*r.columnWeight j i| ≤ r.directedEdgeRowError i j := by
  have hmean : r.classMass i*r.columnWeight j i =
      ∑ x, ∑ y, r.classWeight i x*r.classWeight j y*M.weight (r.vertex i) y := by
    unfold classMass columnWeight
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum,mul_assoc]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [M.weight_symm y (r.vertex i)]
  have he : r.classPairWeight i j-r.classMass i*r.columnWeight j i =
      ∑ x, ∑ y, r.classWeight i x*r.classWeight j y*(M.weight x y-M.weight (r.vertex i) y) := by
    rw [hmean]
    unfold classPairWeight
    simp only [mul_sub,Finset.sum_sub_distrib]
  rw [he,directedEdgeRowError,if_neg hij]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro x _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro y _
  rw [abs_mul,abs_of_nonneg (mul_nonneg (r.classWeight_nonneg i x) (r.classWeight_nonneg j y))]

private theorem sum_directedEdgeRowError (r : PentagonRoots M) :
    (∑ i, ∑ j, r.directedEdgeRowError i j) = r.edgeRowError := by
  rw [r.edgeRowError_eq_double]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_erase_add Finset.univ (r.directedEdgeRowError i) (Finset.mem_univ i)]
  simp only [directedEdgeRowError,if_true,add_zero]
  exact Finset.sum_congr rfl fun j hj => if_neg (Ne.symm (Finset.mem_erase.1 hj).1)

/-- The two conditional means are compared to the same weighted cross
edge. The total ordered asymmetry is at most twice the actual row error. -/
theorem ordered_attachment_asymmetry (r : PentagonRoots M) (hpos : ∀ i, 0 < r.classMass i) :
    (∑ i, ∑ j, r.classMass i*r.classMass j*|r.attachmentMean j i-r.attachmentMean i j|) ≤
      2*r.edgeRowError := by
  have hpoint (i j : Fin 5) :
      r.classMass i*r.classMass j*|r.attachmentMean j i-r.attachmentMean i j| ≤
        r.directedEdgeRowError i j+r.directedEdgeRowError j i := by
    by_cases hij : i=j
    · subst j
      simp only [sub_self,abs_zero,mul_zero,directedEdgeRowError,if_true,add_zero,le_rfl]
    · have hI := r.mul_attachmentMean (hpos i) hij
      have hJ := r.mul_attachmentMean (hpos j) (Ne.symm hij)
      have hμ := mul_nonneg (hpos i).le (hpos j).le
      have he : r.classMass i*r.classMass j*(r.attachmentMean j i-r.attachmentMean i j) =
          r.classMass i*r.columnWeight j i-r.classMass j*r.columnWeight i j := by
        rw [← hI,← hJ]
        ring
      rw [← abs_of_nonneg hμ,← abs_mul,he]
      let K := r.classPairWeight i j
      have hA : |r.classMass i*r.columnWeight j i-K| ≤ r.directedEdgeRowError i j := by
        rw [abs_sub_comm]
        exact r.classPairWeight_near_root hij
      have hB : |K-r.classMass j*r.columnWeight i j| ≤ r.directedEdgeRowError j i := by
        unfold K
        rw [r.classPairWeight_symm i j]
        exact r.classPairWeight_near_root (Ne.symm hij)
      exact (abs_sub_le _ K _).trans (add_le_add hA hB)
  calc
    _ ≤ ∑ i, ∑ j, (r.directedEdgeRowError i j+r.directedEdgeRowError j i) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [show (∑ i, ∑ j, r.directedEdgeRowError j i) = ∑ i, ∑ j, r.directedEdgeRowError i j from
        Finset.sum_comm]
      rw [r.sum_directedEdgeRowError]
      ring

#print axioms ordered_attachment_asymmetry

end Jacobson.FiniteModel.PentagonRoots

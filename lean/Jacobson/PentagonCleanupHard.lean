import Jacobson.PentagonCleanupTransport
import Jacobson.PentagonHardPacking
import Jacobson.PentagonLocalParameters

namespace Jacobson.Pentagon.Cleanup
open Finset FiniteEmbedding
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (χ : Coloring V) (label : V → Fin 5) (γ : ℝ)

theorem reindexed_wrongAuxCount_le (c : Color) (i : Fin 5)
    (x : Part χ label γ (colorOrder c i)) :
    SigmaModel.wrongAuxCount (fun i => Part χ label γ (colorOrder c i))
      (liftedGoodColoring (Part χ label γ) (fun i => Part χ label γ (colorOrder c i))
        (Bad χ label γ) (splitColor χ label γ) (reindexClasses (Part χ label γ) (colorOrder c))) c i x ≤
      goodDegree χ label γ x.val (colorOrder c i) := by
  rw [goodDegree_sums]
  let σ := colorOrder c
  let Q := fun i => Part χ label γ (σ i)
  let f (j : Fin 5) := ∑ y : Part χ label γ j,mismatch χ x.val y.val (σ i) j
  have hf (j : Fin 5) : 0 ≤ f j := sum_nonneg fun y _ => (mismatch_box χ _ _ _ _).1
  have hne : σ (i-1) ≠ σ (i+1) := fun h => SigmaModel.prev_ne_next i (σ.injective h)
  have hbound : f (σ (i-1))+f (σ (i+1)) ≤ ∑ j,f j := by
    have hsub := sum_le_sum_of_subset_of_nonneg
      (show ({σ (i-1),σ (i+1)} : Finset (Fin 5)) ⊆ univ from subset_univ _)
      (fun j _ _ => hf j)
    simpa only [sum_insert (fun h => hne (mem_singleton.mp h)),sum_singleton] using hsub
  refine le_trans ?_ hbound
  apply le_of_eq
  unfold SigmaModel.wrongAuxCount
  rw [Fintype.sum_sum_type]
  have point (a : SigmaModel.PartAux Q i) :
      (if liftedGoodColoring (Part χ label γ) Q (Bad χ label γ) (splitColor χ label γ)
        (reindexClasses (Part χ label γ) σ) (SigmaModel.crossToAux Q i x a) = c then (0:ℝ) else 1) =
      mismatch χ x.val (SigmaModel.auxiliaryVertex Q i a).2.val (σ i)
        (σ (SigmaModel.auxiliaryVertex Q i a).1) := by
    let q := SigmaModel.auxiliaryVertex Q i a
    have hj := SigmaModel.auxiliary_label_ne Q i a
    have hn : x.val ≠ q.2.val := by
      intro h
      exact hj (σ.injective (Option.some.inj (q.2.property.symm.trans (h ▸ x.property))))
    have htemplate : BadModel.templateColor (σ i) (σ q.1) = c := by
      cases a
      · exact colorOrder_previous_template c i
      · exact colorOrder_next_template c i
    unfold liftedGoodColoring SigmaModel.crossToAux splitColor
    rw [← mapEdge_trans,mapped_pair,mismatch,dif_pos hn,htemplate]
    change (if χ (pair q.2.val x.val hn.symm) = c then (0:ℝ) else 1) = _
    rw [pair_symm hn.symm]
    have hiq : σ i ≠ σ q.1 := fun h => hj (σ.injective h.symm)
    change (if χ (pair x.val q.2.val hn) = c then (0:ℝ) else 1) =
      (if σ i ≠ σ q.1 ∧ χ (pair x.val q.2.val hn) ≠ c then 1 else 0)
    by_cases he : χ (pair x.val q.2.val hn) = c <;> simp [hiq,he]
  simp only [point,f,Q,σ,SigmaModel.auxiliaryVertex,Sum.elim_inl,Sum.elim_inr]

end
end Jacobson.Pentagon.Cleanup

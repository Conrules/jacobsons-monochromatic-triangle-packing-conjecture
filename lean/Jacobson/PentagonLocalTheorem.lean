import Jacobson.PentagonCleanupHardConclusion
import Jacobson.PentagonDenseTransfer

namespace Jacobson.Pentagon
open scoped BigOperators
open Finset Cleanup
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem local_packing_of_parameters (χ : Coloring V) (label : V → Fin 5)
    (u δ γ H : ℝ) (hu : 0 ≤ u) (hδ : 0 ≤ δ)
    (hnum : LocalNumericalConditions u δ γ H (773/1000) (11/4))
    (huniform : ∀ b : ℝ,0 ≤ b → b ≤ H →
      0 < reserveMargin u γ H (773/1000) b ∧ 0 < paymentMargin u δ γ H b)
    (hn : 0 < (Fintype.card V:ℝ))
    (hparts : ∀ i,(1/5-u)*(Fintype.card V:ℝ) ≤ ((originalPart label i).card:ℝ) ∧
      ((originalPart label i).card:ℝ) ≤ (1/5+u)*(Fintype.card V:ℝ))
    (hwrong : ((wrongCrossEdges χ label).card:ℝ) ≤ δ*(Fintype.card V:ℝ)^2) :
    ∃ c : Color,∃ w : Triangle V → ℝ,IsFractionalPacking χ c w ∧
      (Fintype.card V:ℝ)^2/20-(Fintype.card V:ℝ)/4 ≤ packingMass w := by
  classical
  rcases hnum with ⟨hH,hHγ,hδsq,hδH,hs,hs₃,hden,hDense,hr₀,hrH,hp₀,hpH⟩
  have hγ : 0 < γ := hH.trans hHγ
  have hb := cleanup_bounds χ label hγ hH.le hHγ hδsq hδH.le hn hparts hwrong
  by_cases hcap : ∀ c : Color,(∑ i,SigmaModel.internalDensity (Part χ label γ)
      (goodColor χ label γ) c i) ≤ (11/4:ℝ)
  · exact packing_of_clean_low_densities χ label u δ γ H hn hs
      (by unfold goodMax; linarith only [hu,hH]) hδ hden huniform hb hcap
  · push_neg at hcap
    obtain ⟨c,hc⟩ := hcap
    have hDensity : (11/4:ℝ) <
        ∑ i,SigmaModel.internalDensity (fun i => Part χ label γ (colorOrder c i))
          (liftedGoodColoring (Part χ label γ) (fun i => Part χ label γ (colorOrder c i))
            (Bad χ label γ) (splitColor χ label γ) (reindexClasses (Part χ label γ) (colorOrder c))) c i := by
      rw [reindexed_internal_density_sum (Part χ label γ) (Bad χ label γ)
        (splitColor χ label γ) (colorOrder c) c]
      exact hc
    have hComp : (1/20:ℝ) <
        goodMin u H*(1-(5-11/4)*goodMax u H)/2-δ-H^2 := by
      simp only [goodMin,goodMax,threePartMin] at hDense ⊢
      nlinarith only [hDense]
    obtain ⟨w,hw,hMass⟩ := packing_dense_from_cleanup χ label γ hb hn hs hComp c hDensity
    refine ⟨c,w,hw,?_⟩
    linarith only [hMass,hn]

theorem local_packing_004 (χ : Coloring V) (label : V → Fin 5)
    (hn : 0 < (Fintype.card V:ℝ))
    (hparts : ∀ i,(1/5-4/1000)*(Fintype.card V:ℝ) ≤ ((originalPart label i).card:ℝ) ∧
      ((originalPart label i).card:ℝ) ≤ (1/5+4/1000)*(Fintype.card V:ℝ))
    (hwrong : ((wrongCrossEdges χ label).card:ℝ) ≤ (57/1000000)*(Fintype.card V:ℝ)^2) :
    ∃ c : Color,∃ w : Triangle V → ℝ,IsFractionalPacking χ c w ∧
      (Fintype.card V:ℝ)^2/20-(Fintype.card V:ℝ)/4 ≤ packingMass w :=
  local_packing_of_parameters χ label (4/1000) (57/1000000) (1472/100000) (46/10000)
    (by norm_num) (by norm_num) local_parameters_004 local_parameters_004_uniform hn hparts hwrong

theorem local_packing_0053 (χ : Coloring V) (label : V → Fin 5)
    (hn : 0 < (Fintype.card V:ℝ))
    (hparts : ∀ i,(1/5-53/10000)*(Fintype.card V:ℝ) ≤ ((originalPart label i).card:ℝ) ∧
      ((originalPart label i).card:ℝ) ≤ (1/5+53/10000)*(Fintype.card V:ℝ))
    (hwrong : ((wrongCrossEdges χ label).card:ℝ) ≤ (505/10000000)*(Fintype.card V:ℝ)^2) :
    ∃ c : Color,∃ w : Triangle V → ℝ,IsFractionalPacking χ c w ∧
      (Fintype.card V:ℝ)^2/20-(Fintype.card V:ℝ)/4 ≤ packingMass w :=
  local_packing_of_parameters χ label (53/10000) (505/10000000) (1386/100000) (433/100000)
    (by norm_num) (by norm_num) local_parameters_0053 local_parameters_0053_uniform hn hparts hwrong

end
end Jacobson.Pentagon

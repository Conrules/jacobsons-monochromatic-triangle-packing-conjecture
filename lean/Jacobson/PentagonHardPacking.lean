import Jacobson.PentagonInternalCounting
import Jacobson.PentagonBadDistance
import Jacobson.PentagonHardPayment

namespace Jacobson.Pentagon
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def colorOrder : Color → (Fin 5 ≃ Fin 5)
  | .red => Equiv.refl _
  | .blue => blueOrder

theorem colorOrder_next_template (c : Color) (i : Fin 5) :
    BadModel.templateColor (colorOrder c i) (colorOrder c (i+1)) = c := by
  cases c <;> fin_cases i <;> decide

theorem colorOrder_previous_template (c : Color) (i : Fin 5) :
    BadModel.templateColor (colorOrder c i) (colorOrder c (i-1)) = c := by
  cases c <;> fin_cases i <;> decide

variable (P : Fin 5 → Type*)
  [∀ i,Fintype (P i)] [∀ i,DecidableEq (P i)] [∀ i,Nonempty (P i)]
variable (B : Type*) [Fintype B] [DecidableEq B]

/-- Both actual one-color constructions, including the bad-vertex
matching family, pay the quadratic target in the low-density branch. -/
theorem hard_branch_packing (χ : Coloring (BadModel.Vertex P B))
    (s A d error R : ℝ) (hs : 0 < s) (hA : 0 < A) (hR : 0 ≤ R)
    (hmin : ∀ i,s ≤ (Fintype.card (P i):ℝ))
    (hmax : ∀ i,(Fintype.card (P i):ℝ) ≤ A)
    (hattain : ∃ i,(Fintype.card (P i):ℝ) = s)
    (hratio : ∀ i j,(Fintype.card (P i):ℝ)/(Fintype.card (P j):ℝ) ≤ R)
    (hcap : ∀ c : Color,(∑ i,SigmaModel.internalDensity (fun i => P (colorOrder c i))
      (liftedGoodColoring P (fun i => P (colorOrder c i)) B χ (reindexClasses P (colorOrder c))) c i) ≤ (11/4:ℝ))
    (hwrong : ∀ c i x,SigmaModel.wrongAuxCount (fun i => P (colorOrder c i))
      (liftedGoodColoring P (fun i => P (colorOrder c i)) B χ (reindexClasses P (colorOrder c))) c i x ≤ error)
    (hbad : ∀ bad : B,∀ r : Fin 5,d*A ≤ BadModel.rawMismatch P B χ bad r)
    (hloss : 2*(773/1000:ℝ)*error/s < 1)
    (hreserve : R*(773/1000:ℝ)/(1-2*(773/1000:ℝ)*error/s)+(Fintype.card B:ℝ)/s ≤ 1)
    (hpay : (Fintype.card B:ℝ) ≤
      2*s*((3/10:ℝ)*d-BadModel.totalWrongCount P B χ/s^2)) :
    ∃ c : Color,∃ w : Triangle (BadModel.Vertex P B) → ℝ,
      IsFractionalPacking χ c w ∧
      ((∑ i,(Fintype.card (P i):ℝ))+(Fintype.card B:ℝ))^2/20-
        (∑ i,(Fintype.card (P i):ℝ))/4 ≤ packingMass w := by
  have hOne (c : Color) := packing_with_reindexed_good_classes P B χ c (colorOrder c) (hcap c)
    s error R hs hR hmin (fun i => ⟨hratio _ _,hratio _ _⟩) (hwrong c) hloss hreserve
  obtain ⟨wr,hr,hMr⟩ := hOne .red
  obtain ⟨wb,hb,hMb⟩ := hOne .blue
  rw [reindexed_internal_card_sum] at hMr hMb
  have hCount := internal_color_total P (goodColoring P B χ)
  have hBad := BadModel.badTotal_lower_of_raw_distance P B χ s A d hs hA hmin hmax hbad
  obtain ⟨i,hi⟩ := hattain
  have hPay := hard_branch_mass_payment (fun i => (Fintype.card (P i):ℝ))
    (∑ i,(Fintype.card (P i):ℝ)) (Fintype.card B:ℝ) s
    ((3/10:ℝ)*d-BadModel.totalWrongCount P B χ/s^2) i rfl hi (Nat.cast_nonneg _) hpay
  have hTotal :
      ((∑ i,(Fintype.card (P i):ℝ))+(Fintype.card B:ℝ))^2/10-
        (∑ i,(Fintype.card (P i):ℝ))/2 ≤ packingMass wr+packingMass wb := by
    linarith only [hMr,hMb,hCount,hBad,hPay]
  by_cases hRed :
      ((∑ i,(Fintype.card (P i):ℝ))+(Fintype.card B:ℝ))^2/20-
        (∑ i,(Fintype.card (P i):ℝ))/4 ≤ packingMass wr
  · exact ⟨.red,wr,hr,hRed⟩
  · refine ⟨.blue,wb,hb,?_⟩
    linarith only [hRed,hTotal]

end
end Jacobson.Pentagon

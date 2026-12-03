import Jacobson.PentagonGoodBadMerge
import Jacobson.PentagonFinite

namespace Jacobson.Pentagon
open scoped BigOperators
noncomputable section

def blueOrder : Fin 5 ≃ Fin 5 where
  toFun := ![0,2,4,1,3]
  invFun := ![0,3,1,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem blueOrder_complements {i j : Fin 5} (hij : i ≠ j) :
    red (blueOrder i) (blueOrder j) = !red i j := by
  fin_cases i <;> fin_cases j
  all_goals first | exact (hij rfl).elim | decide

def reindexClasses (P : Fin 5 → Type*) (σ : Fin 5 ≃ Fin 5) :
    (Σ i, P (σ i)) ≃ (Σ i,P i) := Equiv.sigmaCongrLeft σ

theorem reindexClasses_preserves_classes (P : Fin 5 → Type*) (σ : Fin 5 ≃ Fin 5)
    (x y : Σ i,P (σ i)) :
    (reindexClasses P σ x).fst = (reindexClasses P σ y).fst ↔ x.fst = y.fst := by
  change σ x.fst = σ y.fst ↔ _
  exact σ.injective.eq_iff

variable (P : Fin 5 → Type*)
  [∀ i,Fintype (P i)] [∀ i,DecidableEq (P i)] [∀ i,Nonempty (P i)]
variable (B : Type*) [Fintype B] [DecidableEq B]

theorem packing_with_reindexed_good_classes
    (χ : Coloring (BadModel.Vertex P B)) (c : Color) (σ : Fin 5 ≃ Fin 5)
    (hcap : (∑ i,SigmaModel.internalDensity (fun i => P (σ i))
      (liftedGoodColoring P (fun i => P (σ i)) B χ (reindexClasses P σ)) c i) ≤ (11/4:ℝ))
    (s error R : ℝ) (hs : 0 < s) (hR : 0 ≤ R)
    (hmin : ∀ i,s ≤ (Fintype.card (P i):ℝ))
    (hratio : ∀ i,(Fintype.card (P (σ i)):ℝ)/(Fintype.card (P (σ (i+1))):ℝ) ≤ R ∧
      (Fintype.card (P (σ (i+1))):ℝ)/(Fintype.card (P (σ i)):ℝ) ≤ R)
    (hwrong : ∀ i x,SigmaModel.wrongAuxCount (fun i => P (σ i))
      (liftedGoodColoring P (fun i => P (σ i)) B χ (reindexClasses P σ)) c i x ≤ error)
    (hloss : 2*(773/1000:ℝ)*error/s < 1)
    (hreserve : R*(773/1000:ℝ)/(1-2*(773/1000:ℝ)*error/s)+(Fintype.card B:ℝ)/s ≤ 1) :
    ∃ w : Triangle (BadModel.Vertex P B) → ℝ, IsFractionalPacking χ c w ∧
      packingMass w =
        (∑ i,((SigmaModel.internalEdges (fun i => P (σ i))
          (liftedGoodColoring P (fun i => P (σ i)) B χ (reindexClasses P σ)) c i).card:ℝ))+
        BadModel.badTotal P B χ s c := by
  apply combine_good_and_bad P (fun i => P (σ i)) B χ c (reindexClasses P σ)
    (reindexClasses_preserves_classes P σ) hcap s error R hs hR hmin
    (fun i => hmin (σ i)) hratio hwrong hloss hreserve

end
end Jacobson.Pentagon

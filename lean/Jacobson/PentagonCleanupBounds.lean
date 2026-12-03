
import Jacobson.PentagonCleanupCharge

/-! Quantitative form of the cleanup theorem used in the five-part argument. -/
namespace Jacobson.Pentagon.Cleanup

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (χ : Coloring V) (label : V → Fin 5)

local notation "size" => ((Fintype.card V : ℕ) : ℝ)

/-- The size, degree and global budgets for the exceptional-point split.
The bad set has size `(bad χ label γ).card`; all quantities are unnormalized. -/
structure Bounds (u δ γ H : ℝ) : Prop where
  badCount : ((bad χ label γ).card : ℝ) ≤ H*size
  sizes : ∀ i,
      (1/5-u-H)*size ≤ ((goodPart χ label γ i).card:ℝ) ∧
      ((goodPart χ label γ i).card:ℝ) ≤ (1/5+u+H)*size - ((bad χ label γ).card:ℝ)
  goodDegreeBound : ∀ x i, cleanLabel χ label γ x = some i →
      goodDegree χ label γ x i ≤ (γ+H)*size - ((bad χ label γ).card:ℝ)
  badDegreeBound : ∀ x, cleanLabel χ label γ x = none →
      ∀ i, (γ-H)*size ≤ goodDegree χ label γ x i
  totalWrongBound : finalWrongTotal χ label γ ≤
      δ*size^2+(H*size-((bad χ label γ).card:ℝ))^2

theorem cleanup_bounds {u δ γ H : ℝ} (hγ : 0 < γ) (hH : 0 ≤ H) (hH' : H < γ)
    (hδ : 2*δ < γ^2) (hδ' : δ ≤ γ*H-H^2/2)
    (hn : 0 < size)
    (hpart : ∀ i, (1/5-u)*size ≤ ((originalPart label i).card:ℝ) ∧
      ((originalPart label i).card:ℝ) ≤ (1/5+u)*size)
    (hwrong : ((wrongCrossEdges χ label).card:ℝ) ≤ δ*size^2) :
    Bounds χ label u δ γ H := by
  have hwrong' : wrongTotal χ label ≤ _ := (wrongTotal_eq χ label).trans_le hwrong
  have hex := exceptional_card_le χ label γ H δ hγ hH hH' hδ hδ' hn hwrong'
  let a : ℝ := (exceptional χ label γ).card
  let m : ℝ := (bad χ label γ).card
  let r : ℝ := (reassigned χ label γ).card
  have he : r+m = a := by dsimp [r,m,a]; exact_mod_cast reassigned_and_bad χ label γ
  have hr : 0 ≤ r := by positivity
  have ha : a ≤ H*size := hex
  have hr' : r ≤ H*size-m := by linarith only [he,ha]
  refine ⟨by change m ≤ _; linarith only [he,ha,hr],?_,?_,?_,?_⟩
  · intro i
    obtain ⟨lo,hi⟩ := goodPart_compare χ label γ i
    have h₁ : ((originalPart label i).card:ℝ) ≤ ((goodPart χ label γ i).card:ℝ)+a := by
      dsimp [a]
      exact_mod_cast lo
    have h₂ : ((goodPart χ label γ i).card:ℝ) ≤ ((originalPart label i).card:ℝ)+r := by
      dsimp [r]
      exact_mod_cast hi
    obtain ⟨h₃,h₄⟩ := hpart i
    change _ ∧ _ ≤ _ - m
    constructor <;> linarith only [h₁,h₂,h₃,h₄,ha,hr']
  · intro x i h
    have h₁ := cleanLabel_good χ label γ h
    have h₂ : goodDegree χ label γ x i ≤ wrongDegree χ label x i+r :=
      (goodDegree_compare χ label γ x i).2
    change _ ≤ _ - m
    linarith only [h₁,h₂,hr']
  · intro x h i
    have h₁ := cleanLabel_bad χ label γ h i
    have h₂ : wrongDegree χ label x i-a ≤ goodDegree χ label γ x i :=
      (goodDegree_compare χ label γ x i).1
    linarith only [h₁,h₂,ha]
  · change _ ≤ δ*size^2+(H*size-m)^2
    have hcharge := finalWrongTotal_bound χ label γ
    change finalWrongTotal χ label γ ≤ wrongTotal χ label+r^2 at hcharge
    have hz : r^2 ≤ (H*size-m)^2 := by gcongr
    linarith only [hcharge,hz,hwrong']

end Jacobson.Pentagon.Cleanup


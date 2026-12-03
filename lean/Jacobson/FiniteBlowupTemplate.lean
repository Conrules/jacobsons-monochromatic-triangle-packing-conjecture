
import Jacobson.FiniteBlowupPentagon
import Jacobson.EffectiveSupportFiniteRootReassignment
import Jacobson.EffectiveSupportFiniteOrientation

/-! Use the original colors and fees of a weighted model when applying
a local packing theorem to a five-class partition. -/
namespace Jacobson.Blowup

open Finset FiniteModel Pentagon

/-- Local packing theorem in the units of the original statement. -/
def NearTemplatePacking (u δ : ℝ) : Prop :=
  ∃ (A : ℝ) (N : ℕ), ∀ {W : Type} [Fintype W] [DecidableEq W]
    (χ : Coloring W) (p : W → Fin 5),
    N ≤ Fintype.card W →
    (∀ i, (((univ : Finset W).filter (fun x => p x = i)).card:ℝ)/(Fintype.card W:ℝ) ∈
      Set.Ioo (1/5-u) (1/5+u)) →
    ((wrongCrossEdges χ p).card:ℝ) < δ * (Fintype.card W:ℝ)^2 →
    ∃ c : Color, ∃ x : Triangle W → ℝ, IsFractionalPacking χ c x ∧
      (Fintype.card W:ℝ)^2/20-A*(Fintype.card W:ℝ) ≤ packingMass x

variable {V : Type} [Fintype V] [DecidableEq V]

theorem wrongMass_swap_eq (M : FiniteModel V) (label : V → Fin 5) :
    wrongMass M.swapColors label = M.wrongCrossMass label := by
  have hp (x y : V) : wrongPair M.swapColors label x y = M.wrongBetween x y (label x) (label y) := by
    unfold wrongPair FiniteModel.wrongBetween
    by_cases h : label x = label y
    · simp [h]
    · cases hc : M.color x y <;> cases ht : red (label x) (label y) <;>
        simp [FiniteModel.swapColors,FiniteModel.other,asBool,BadModel.templateColor,h,hc,ht]
  unfold wrongMass wrongCrossMass pairStat meanEdge FlagSampling.expect
  change (∑ x, M.vertexMass x*∑ y,M.vertexMass y*wrongPair M.swapColors label x y)/2 = _
  simp_rw [hp]

theorem fee_ge_of_weighted_template (M : FiniteModel V) (label : V → Fin 5) {u δ : ℝ}
    (pack : NearTemplatePacking u δ)
    (hmass : ∀ i, |M.partMass label i-1/5| < u) (hwrong : M.wrongCrossMass label < δ) :
    (1/10:ℝ) ≤ max (M.fee .red) (M.fee .blue) := by
  obtain ⟨A,N,hp⟩ := pack
  have hpart (i : Fin 5) :
      (∑ x ∈ (univ : Finset V).filter (fun x => label x=i), M.swapColors.vertexMass x) ∈
        Set.Ioo (1/5-u) (1/5+u) := by
    rw [sum_filter]
    have he : (∑ x, if label x=i then M.swapColors.vertexMass x else 0) = M.partMass label i := rfl
    rw [he]
    have H := abs_lt.mp (hmass i)
    exact ⟨by linarith only [H.1],by linarith only [H.2]⟩
  have hw : wrongMass M.swapColors label < δ := (wrongMass_swap_eq M label).trans_lt hwrong
  have H := fee_ge_of_near_packing M.swapColors label (A:=A) (N:=N) hpart hw hp
  simpa only [swapColors_fee,FiniteModel.other,max_comm] using H

end Jacobson.Blowup


import Jacobson.PentagonLocalTheorem
import Jacobson.FiniteBlowupTemplate

namespace Jacobson.Pentagon
open scoped BigOperators
open Finset Cleanup
noncomputable section

theorem nearTemplate_of_local_packing (u δ : ℝ)
    (pack : ∀ {V : Type} [Fintype V] [DecidableEq V] (χ : Coloring V) (label : V → Fin 5),
      0 < (Fintype.card V:ℝ) →
      (∀ i,(1/5-u)*(Fintype.card V:ℝ) ≤ ((originalPart label i).card:ℝ) ∧
        ((originalPart label i).card:ℝ) ≤ (1/5+u)*(Fintype.card V:ℝ)) →
      ((wrongCrossEdges χ label).card:ℝ) ≤ δ*(Fintype.card V:ℝ)^2 →
      ∃ c : Color,∃ w : Triangle V → ℝ,IsFractionalPacking χ c w ∧
        (Fintype.card V:ℝ)^2/20-(Fintype.card V:ℝ)/4 ≤ packingMass w) :
    Blowup.NearTemplatePacking u δ := by
  refine ⟨1/4,1,?_⟩
  intro V _ _ χ label hN hparts hwrong
  have hn : 0 < (Fintype.card V:ℝ) := by
    exact_mod_cast (show 0 < Fintype.card V by omega)
  have hp (i : Fin 5) :
      (1/5-u)*(Fintype.card V:ℝ) ≤ ((originalPart label i).card:ℝ) ∧
      ((originalPart label i).card:ℝ) ≤ (1/5+u)*(Fintype.card V:ℝ) := by
    constructor
    · exact ((lt_div_iff₀ hn).1 (hparts i).1).le
    · exact ((div_lt_iff₀ hn).1 (hparts i).2).le
  obtain ⟨c,w,hw,hMass⟩ := pack χ label hn hp hwrong.le
  refine ⟨c,w,hw,?_⟩
  linarith only [hMass]

theorem nearTemplatePacking_004 : Blowup.NearTemplatePacking (4/1000) (57/1000000) :=
  nearTemplate_of_local_packing _ _ local_packing_004

theorem nearTemplatePacking_0053 : Blowup.NearTemplatePacking (53/10000) (505/10000000) :=
  nearTemplate_of_local_packing _ _ local_packing_0053

theorem no_weighted_low_fee_partition {V : Type} [Fintype V] [DecidableEq V]
    (M : FiniteModel V) (label : V → Fin 5)
    (hparts : ∀ i, |M.partMass label i-1/5| < 4/1000)
    (hwrong : M.wrongCrossMass label < 57/1000000)
    (hred : M.fee .red < 1/10) (hblue : M.fee .blue < 1/10) : False := by
  have h := Blowup.fee_ge_of_weighted_template M label nearTemplatePacking_004 hparts hwrong
  exact (max_lt_iff.mpr ⟨hred,hblue⟩).not_ge h

end
end Jacobson.Pentagon

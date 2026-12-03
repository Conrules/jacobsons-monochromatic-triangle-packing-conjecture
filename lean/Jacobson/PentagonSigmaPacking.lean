import Jacobson.PentagonSigmaCapacity
import Mathlib.Tactic

namespace Jacobson.Pentagon.SigmaModel
open Finset
open scoped BigOperators
noncomputable section

variable (P : Fin 5 → Type*) [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
  [∀ i, Nonempty (P i)]
variable (χ : Coloring (Vertex P)) (c : Color)

/-- A genuine finite-graph packing. All triangle, incidence, load and
deletion hypotheses of the auxiliary-family theorem are discharged from
the coloring and the indicated degree/size conditions. -/
theorem packing_all_internal_edges
    (hcap : (∑ i, internalDensity P χ c i) ≤ (11/4 : ℝ))
    (s g R : ℝ) (hs : 0 < s) (hR : 0 ≤ R)
    (hmin : ∀ i, s ≤ partSize P i)
    (hratio : ∀ i, partSize P i/partSize P (i+1) ≤ R ∧
      partSize P (i+1)/partSize P i ≤ R)
    (hwrong : ∀ i x, wrongAuxCount P χ c i x ≤ g)
    (hloss : 2*(773/1000 : ℝ)*g/s < 1)
    (hreserve : (R*(773/1000 : ℝ))/(1-2*(773/1000 : ℝ)*g/s) ≤ 1) :
    ∃ w : Triangle (Vertex P) → ℝ,
      IsFractionalPacking χ c w ∧
        packingMass w = ∑ i, ((internalEdges P χ c i).card : ℝ) := by
  obtain ⟨D⟩ := allocation_exists P χ c hcap
  obtain ⟨w,hw,hm⟩ := Dependent.packing_from_auxiliary_candidates χ c
    (candidateTriangle P (χ := χ) (c := c)) (originEdge P)
    (ClassInternal Sigma.fst) (candidateValid P (χ := χ) (c := c))
    (candidateWeight P χ c D) (2*(773/1000)*g/s) (R*(773/1000))
    hloss (origin_injective P)
    (fun o a => auxiliaryWeight_nonnegative P χ c D o.fst a)
    (fun o => auxiliaryWeight_total P χ c D o.fst)
    (candidate_deleted_bound P χ c D s g hs hmin hwrong)
    (candidate_monochromatic P)
    (candidate_internal_incident P)
    (raw_cross_capacity P χ c D R hR hratio) hreserve
  refine ⟨w,hw,hm.trans ?_⟩
  simp [Origin,Fintype.card_sigma]

end
end Jacobson.Pentagon.SigmaModel

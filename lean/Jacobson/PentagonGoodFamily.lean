import Jacobson.PentagonSigmaPacking
import Mathlib.Tactic

namespace Jacobson.Pentagon.SigmaModel
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

variable (P : Fin 5 → Type*) [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
  [∀ i, Nonempty (P i)]
variable (χ : Coloring (Vertex P)) (c : Color)
variable (D : CyclicAllocationData (internalDensity P χ c))

def normalizedWeight (o : Origin P χ c) : PartAux P o.fst → ℝ :=
  Dependent.normalizedSurvivor (candidateWeight P χ c D) (candidateValid P (χ := χ) (c := c)) o

abbrev CandidateIndex := Σ o : Origin P χ c, PartAux P o.fst

def indexedTriangle (i : CandidateIndex P χ c) : Triangle (Vertex P) :=
  candidateTriangle P i.fst i.snd

def indexedWeight (i : CandidateIndex P χ c) : ℝ := normalizedWeight P χ c D i.fst i.snd

theorem normalizedWeight_monochromatic (o : Origin P χ c) (a : PartAux P o.fst)
    (h : 0 < normalizedWeight P χ c D o a) :
    Monochromatic χ c (candidateTriangle P o a) := by
  apply candidate_monochromatic P o a
  by_contra hv
  have hz : normalizedWeight P χ c D o a = 0 := by
    simp [normalizedWeight,Dependent.normalizedSurvivor,hv]
  linarith

variable (s g : ℝ) (hs : 0 < s) (hmin : ∀ i, s ≤ partSize P i)
  (hwrong : ∀ i x, wrongAuxCount P χ c i x ≤ g)
  (hloss : 2*(773/1000 : ℝ)*g/s < 1)
include s g hs hmin hwrong

theorem surviving_lower (o : Origin P χ c) :
    1-2*(773/1000 : ℝ)*g/s ≤
      Dependent.survivingMass (candidateWeight P χ c D) (candidateValid P (χ := χ) (c := c)) o :=
  Dependent.surviving_mass_lower _ _ (2*(773/1000)*g/s)
    (fun o => auxiliaryWeight_total P χ c D o.fst)
    (candidate_deleted_bound P χ c D s g hs hmin hwrong) o

include hloss

theorem normalizedWeight_nonnegative (o : Origin P χ c) (a : PartAux P o.fst) :
    0 ≤ normalizedWeight P χ c D o a := by
  exact (Dependent.normalized_survivor_bound (candidateWeight P χ c D)
    (candidateValid P (χ := χ) (c := c)) (2*(773/1000)*g/s) hloss
    (fun o a => auxiliaryWeight_nonnegative P χ c D o.fst a)
    (surviving_lower P χ c D s g hs hmin hwrong) o a).1

theorem normalizedWeight_total (o : Origin P χ c) :
    (∑ a, normalizedWeight P χ c D o a) = 1 := by
  unfold normalizedWeight
  apply Dependent.normalized_survivor_total (candidateWeight P χ c D)
    (candidateValid P (χ := χ) (c := c)) o
  have h := surviving_lower P χ c D s g hs hmin hwrong o
  linarith

theorem indexedWeight_total :
    (∑ i : CandidateIndex P χ c, indexedWeight P χ c D i) =
      ∑ i, ((internalEdges P χ c i).card : ℝ) := by
  unfold indexedWeight
  rw [Fintype.sum_sigma]
  simp_rw [normalizedWeight_total P χ c D s g hs hmin hwrong hloss]
  simp [Origin,Fintype.card_sigma]

theorem normalizedWeight_internal (f : Edge (Vertex P)) (hf : ClassInternal Sigma.fst f) :
    (∑ i : CandidateIndex P χ c, if Incident f (indexedTriangle P χ c i)
      then indexedWeight P χ c D i else 0) ≤ 1 := by
  have h := Dependent.internal_origin_load (candidateTriangle P) (originEdge P)
    (normalizedWeight P χ c D) (origin_injective P)
    (normalizedWeight_total P χ c D s g hs hmin hwrong hloss) f
    (candidate_internal_incident P f hf)
  unfold indexedTriangle indexedWeight
  rw [Fintype.sum_sigma]
  exact h

theorem normalizedWeight_cross (R : ℝ) (hR : 0 ≤ R)
    (hratio : ∀ i, partSize P i/partSize P (i+1) ≤ R ∧
      partSize P (i+1)/partSize P i ≤ R)
    (f : Edge (Vertex P)) (hf : ¬ ClassInternal Sigma.fst f) :
    (∑ i : CandidateIndex P χ c, if Incident f (indexedTriangle P χ c i)
      then indexedWeight P χ c D i else 0) ≤
      (R*(773/1000 : ℝ))/(1-2*(773/1000 : ℝ)*g/s) := by
  have h := Dependent.normalized_survivor_load (candidateWeight P χ c D)
    (candidateValid P (χ := χ) (c := c))
    (fun o a => Incident f (candidateTriangle P o a))
    (2*(773/1000)*g/s) (R*(773/1000)) hloss
    (fun o a => auxiliaryWeight_nonnegative P χ c D o.fst a)
    (surviving_lower P χ c D s g hs hmin hwrong)
    (raw_cross_capacity P χ c D R hR hratio f hf)
  unfold indexedTriangle indexedWeight normalizedWeight
  rw [Fintype.sum_sigma]
  exact h

end
end Jacobson.Pentagon.SigmaModel

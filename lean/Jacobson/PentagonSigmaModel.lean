import Jacobson.PentagonPartGeometry
import Jacobson.PentagonGraphDegree
import Jacobson.PentagonAllocationData
import Jacobson.PentagonDependentPacking
import Mathlib.Tactic

namespace Jacobson.Pentagon.SigmaModel
open Finset
open scoped BigOperators
noncomputable section

variable (P : Fin 5 → Type*) [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]

abbrev Vertex := Σ i, P i

def internalEdges (χ : Coloring (Vertex P)) (c : Color) (i : Fin 5) :
    Finset (Edge (P i)) :=
  univ.filter (fun e => χ (mapEdge (partEmbedding P i) e) = c)

abbrev LocalEdge (χ : Coloring (Vertex P)) (c : Color) (i : Fin 5) :=
  ↥(internalEdges P χ c i)

abbrev Origin (χ : Coloring (Vertex P)) (c : Color) := Σ i, LocalEdge P χ c i

abbrev PartAux (i : Fin 5) := P (i-1) ⊕ P (i+1)

def originEdge {χ : Coloring (Vertex P)} {c : Color} (o : Origin P χ c) : Edge (Vertex P) :=
  mapEdge (partEmbedding P o.fst) o.snd.val

theorem origin_color {χ : Coloring (Vertex P)} {c : Color} (o : Origin P χ c) :
    χ (originEdge P o) = c := by
  exact (mem_filter.mp o.snd.property).2

theorem origin_label {χ : Coloring (Vertex P)} {c : Color} (o : Origin P χ c)
    (x : Vertex P) (hx : x ∈ (originEdge P o).val) : x.fst = o.fst := by
  rcases (mem_mapEdge _ _ _).mp hx with ⟨a,ha,rfl⟩
  rfl

theorem origin_injective {χ : Coloring (Vertex P)} {c : Color} :
    Function.Injective (originEdge P (χ := χ) (c := c)) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ h
  have hne : e.val.val.Nonempty := card_pos.mp (by rw [e.val.property]; decide)
  obtain ⟨a,ha⟩ := hne
  have hmem : (partEmbedding P i a) ∈ (originEdge P ⟨i,e⟩).val := by
    exact (mem_mapEdge _ _ _).mpr ⟨a,ha,rfl⟩
  rw [h] at hmem
  have hij : i = j := origin_label P ⟨j,f⟩ _ hmem
  subst j
  have hef : e = f := Subtype.ext (mapEdge_injective (partEmbedding P i) h)
  subst f
  rfl

theorem prev_ne (i : Fin 5) : i-1 ≠ i := by fin_cases i <;> decide
theorem next_ne (i : Fin 5) : i+1 ≠ i := by fin_cases i <;> decide
theorem prev_ne_next (i : Fin 5) : i-1 ≠ i+1 := by fin_cases i <;> decide

def auxiliaryVertex (i : Fin 5) : PartAux P i → Vertex P :=
  Sum.elim (Sigma.mk (i-1)) (Sigma.mk (i+1))

theorem auxiliary_label_ne (i : Fin 5) (a : PartAux P i) :
    (auxiliaryVertex P i a).fst ≠ i := by
  cases a with
  | inl a => exact prev_ne i
  | inr a => exact next_ne i

theorem auxiliary_not_mem {χ : Coloring (Vertex P)} {c : Color}
    (o : Origin P χ c) (a : PartAux P o.fst) :
    auxiliaryVertex P o.fst a ∉ (originEdge P o).val := by
  intro hm
  exact auxiliary_label_ne P o.fst a (origin_label P o _ hm)

def candidateTriangle {χ : Coloring (Vertex P)} {c : Color}
    (o : Origin P χ c) (a : PartAux P o.fst) : Triangle (Vertex P) :=
  edgeVertexTriangle (originEdge P o) (auxiliaryVertex P o.fst a) (auxiliary_not_mem P o a)

def candidateValid {χ : Coloring (Vertex P)} {c : Color}
    (o : Origin P χ c) (a : PartAux P o.fst) : Prop :=
  ∀ b : (originEdge P o).val,
    χ (attachedCrossEdge (originEdge P o) (auxiliaryVertex P o.fst a)
      (auxiliary_not_mem P o a) b) = c

instance candidateValidDecidable {χ : Coloring (Vertex P)} {c : Color}
    (o : Origin P χ c) (a : PartAux P o.fst) : Decidable (candidateValid P o a) :=
  inferInstanceAs (Decidable (∀ b : (originEdge P o).val, _))

theorem candidate_monochromatic {χ : Coloring (Vertex P)} {c : Color}
    (o : Origin P χ c) (a : PartAux P o.fst) (hv : candidateValid P o a) :
    Monochromatic χ c (candidateTriangle P o a) := by
  exact (monochromatic_edgeVertexTriangle_iff χ c _ _ _).mpr ⟨origin_color P o,hv⟩

theorem candidate_internal_incident {χ : Coloring (Vertex P)} {c : Color}
    (f : Edge (Vertex P)) (hf : ClassInternal Sigma.fst f)
    (o : Origin P χ c) (a : PartAux P o.fst) :
    Incident f (candidateTriangle P o a) ↔ originEdge P o = f := by
  have h := internal_incident_attached_iff Sigma.fst o.fst
    (originEdge P o) f (auxiliaryVertex P o.fst a) (auxiliary_not_mem P o a)
    (fun x hx => origin_label P o x hx) (auxiliary_label_ne P o.fst a) hf
  exact h.trans eq_comm

def partSize (i : Fin 5) : ℝ := Fintype.card (P i)

def internalDensity (χ : Coloring (Vertex P)) (c : Color) (i : Fin 5) : ℝ :=
  2*(internalEdges P χ c i).card/(partSize P i)^2

def internalDegree (χ : Coloring (Vertex P)) (c : Color) (i : Fin 5) (a : P i) : ℝ :=
  normalizedIncidenceDegree (partSize P i)
    (fun (e : LocalEdge P χ c i) b => b ∈ e.val.val) a

theorem partSize_pos [∀ i, Nonempty (P i)] (i : Fin 5) : 0 < partSize P i := by
  change 0 < (Fintype.card (P i) : ℝ)
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (P i))

theorem degree_nonnegative [∀ i, Nonempty (P i)]
    (χ : Coloring (Vertex P)) (c : Color) (i : Fin 5) (a : P i) :
    0 ≤ internalDegree P χ c i a :=
  normalizedIncidenceDegree_nonnegative _ (partSize_pos P i) _ a

theorem degree_le_one [∀ i, Nonempty (P i)]
    (χ : Coloring (Vertex P)) (c : Color) (i : Fin 5) (a : P i) :
    internalDegree P χ c i a ≤ 1 :=
  normalized_internal_edge_degree_le_one (internalEdges P χ c i) a Fintype.card_pos

theorem degree_mean [∀ i, Nonempty (P i)]
    (χ : Coloring (Vertex P)) (c : Color) (i : Fin 5) :
    (∑ a, internalDegree P χ c i a) = partSize P i*internalDensity P χ c i :=
  internal_edge_degree_mean _ _ (ne_of_gt (partSize_pos P i))

end
end Jacobson.Pentagon.SigmaModel

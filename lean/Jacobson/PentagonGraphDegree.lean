import Jacobson.PentagonGraphGeometry
import Jacobson.PentagonCyclicDistribution
import Mathlib.Tactic

namespace Jacobson.Pentagon
open Finset
open scoped BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev edgeIncidentFiber (edges : Finset (Edge V)) (a : V) :=
  {e : edges // a ∈ e.val.val}

def otherEndpoint (edges : Finset (Edge V)) (a : V) (e : edgeIncidentFiber edges a) : V :=
  Classical.choose (edge_pair_of_mem e.val.val a e.property)

theorem otherEndpoint_spec (edges : Finset (Edge V)) (a : V)
    (e : edgeIncidentFiber edges a) :
    ∃ h : a ≠ otherEndpoint edges a e,
      e.val.val = pairEdge a (otherEndpoint edges a e) h :=
  Classical.choose_spec (edge_pair_of_mem e.val.val a e.property)

theorem otherEndpoint_injective (edges : Finset (Edge V)) (a : V) :
    Function.Injective (otherEndpoint edges a) := by
  intro e f hef
  obtain ⟨he,heq⟩ := otherEndpoint_spec edges a e
  obtain ⟨hf,hfq⟩ := otherEndpoint_spec edges a f
  apply Subtype.ext
  apply Subtype.ext
  rw [heq,hfq]
  apply Subtype.ext
  simp only [pairEdge]
  rw [hef]

theorem internal_edge_incidence_count_le_card
    (edges : Finset (Edge V)) (a : V) :
    (∑ e : edges, if a ∈ e.val.val then (1 : ℝ) else 0) ≤ (Fintype.card V : ℝ) := by
  have hcard : Fintype.card (edgeIncidentFiber edges a) ≤ Fintype.card V :=
    Fintype.card_le_of_injective (otherEndpoint edges a) (otherEndpoint_injective edges a)
  have hc : (∑ e : edges, if a ∈ e.val.val then (1 : ℝ) else 0) =
      (Fintype.card (edgeIncidentFiber edges a) : ℝ) := by
    change _ = (Fintype.card {e : edges // a ∈ e.val.val} : ℝ)
    rw [Fintype.card_subtype]
    simp
  rw [hc]
  exact_mod_cast hcard

theorem normalized_internal_edge_degree_le_one
    (edges : Finset (Edge V)) (a : V) (hV : 0 < Fintype.card V) :
    normalizedIncidenceDegree (Fintype.card V : ℝ)
      (fun (e : edges) b => b ∈ e.val.val) a ≤ 1 := by
  have hsize : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hV
  apply (div_le_iff₀ hsize).2
  simpa using internal_edge_incidence_count_le_card edges a

end
end Jacobson.Pentagon

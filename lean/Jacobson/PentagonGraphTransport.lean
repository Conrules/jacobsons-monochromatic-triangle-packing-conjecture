import Jacobson.PentagonPartGeometry
import Jacobson.PentagonPackingTransport
import Mathlib.Tactic

namespace Jacobson.Pentagon
open Finset
open scoped BigOperators
noncomputable section

variable {V W I : Type*} [DecidableEq V] [DecidableEq W]

def mapTriangle (f : V ↪ W) (t : Triangle V) : Triangle W :=
  ⟨t.val.map f,by simp [t.property]⟩

theorem incident_map_iff (f : V ↪ W) (e : Edge V) (t : Triangle V) :
    Incident (mapEdge f e) (mapTriangle f t) ↔ Incident e t := by
  change e.val.map f ⊆ t.val.map f ↔ e.val ⊆ t.val
  exact Finset.map_subset_map

theorem edge_preimage_of_incident (f : V ↪ W) (e : Edge W) (t : Triangle V)
    (h : Incident e (mapTriangle f t)) :
    ∃ e' : Edge V, mapEdge f e' = e := by
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp e.property
  obtain ⟨a,ha,hax⟩ := mem_map.mp (h (show x ∈ e.val by simp [he]))
  obtain ⟨b,hb,hby⟩ := mem_map.mp (h (show y ∈ e.val by simp [he]))
  have hab : a ≠ b := by
    intro hab
    exact hxy (hax.symm.trans ((congrArg f hab).trans hby))
  refine ⟨pairEdge a b hab,Subtype.ext ?_⟩
  simp [mapEdge,pairEdge,he,hax,hby]

theorem monochromatic_map (f : V ↪ W) (χ : Coloring W) (c : Color)
    (t : Triangle V) (h : Monochromatic (fun e => χ (mapEdge f e)) c t) :
    Monochromatic χ c (mapTriangle f t) := by
  intro e he
  obtain ⟨e',rfl⟩ := edge_preimage_of_incident f e t he
  exact h e' ((incident_map_iff f e' t).mp he)

theorem indexed_mapped_load_le [Fintype I]
    (f : V ↪ W) (triangle : I → Triangle V) (mass : I → ℝ)
    (B : ℝ) (hB : 0 ≤ B)
    (hload : ∀ e : Edge V, (∑ i, if Incident e (triangle i) then mass i else 0) ≤ B)
    (e : Edge W) :
    (∑ i, if Incident e (mapTriangle f (triangle i)) then mass i else 0) ≤ B := by
  classical
  by_cases hp : ∃ e' : Edge V, mapEdge f e' = e
  · obtain ⟨e',rfl⟩ := hp
    simpa only [incident_map_iff] using hload e'
  · have hz (i : I) : ¬ Incident e (mapTriangle f (triangle i)) := by
      intro hi
      exact hp (edge_preimage_of_incident f e (triangle i) hi)
    simp only [if_neg (hz _),Finset.sum_const_zero]
    exact hB

theorem embed_fractional_packing [Fintype V] [Fintype W]
    (f : V ↪ W) (χ : Coloring W) (c : Color) (x : Triangle V → ℝ)
    (hx : IsFractionalPacking (fun e => χ (mapEdge f e)) c x) :
    ∃ y : Triangle W → ℝ, IsFractionalPacking χ c y ∧ packingMass y = packingMass x := by
  let triangle : Triangle V → Triangle W := mapTriangle f
  refine ⟨transportedWeights triangle x,?_,?_⟩
  · apply transported_fractional_packing χ c triangle x hx.1
    · intro t ht
      exact monochromatic_map f χ c t (hx.2.1 t ht)
    · intro e
      apply indexed_mapped_load_le f (fun t => t) x 1 (by norm_num) _ e
      intro e'
      simpa [edgeTriangles,Finset.sum_filter] using hx.2.2 e'
  · rw [transported_mass]
    rfl

end
end Jacobson.Pentagon

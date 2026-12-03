import Jacobson.Statement
import Mathlib.Tactic

namespace Jacobson.Pentagon
open Finset
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

def pairEdge (x y : V) (h : x ≠ y) : Edge V :=
  ⟨{x,y},card_eq_two.mpr ⟨x,y,h,rfl⟩⟩

theorem pairEdge_symm (x y : V) (h : x ≠ y) :
    pairEdge x y h = pairEdge y x h.symm := Subtype.ext (pair_comm _ _)

theorem edge_pair_of_mem (e : Edge V) (a : V) (ha : a ∈ e.val) :
    ∃ b : V, ∃ h : a ≠ b, e = pairEdge a b h := by
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp e.property
  have ham : a = x ∨ a = y := by simpa [he] using ha
  rcases ham with rfl | rfl
  · exact ⟨y,hxy,Subtype.ext he⟩
  · exact ⟨x,hxy.symm,Subtype.ext (he.trans (pair_comm _ _))⟩

def edgeVertexTriangle (e : Edge V) (a : V) (ha : a ∉ e.val) : Triangle V :=
  ⟨insert a e.val,by simp [ha,e.property]⟩

def attachedCrossEdge (e : Edge V) (a : V) (ha : a ∉ e.val)
    (b : e.val) : Edge V :=
  pairEdge a b.val (fun h => ha (h ▸ b.property))

theorem origin_incident_edgeVertexTriangle (e : Edge V) (a : V) (ha : a ∉ e.val) :
    Incident e (edgeVertexTriangle e a ha) := by
  exact subset_insert _ _

theorem cross_incident_edgeVertexTriangle (e : Edge V) (a : V) (ha : a ∉ e.val)
    (b : e.val) : Incident (attachedCrossEdge e a ha b) (edgeVertexTriangle e a ha) := by
  change {a,b.val} ⊆ insert a e.val
  simp only [insert_subset_iff,singleton_subset_iff]
  exact ⟨mem_insert_self _ _,mem_insert_of_mem b.property⟩

theorem incident_edgeVertexTriangle_iff (e f : Edge V) (a : V) (ha : a ∉ e.val) :
    Incident f (edgeVertexTriangle e a ha) ↔
      f = e ∨ ∃ b : e.val, f = attachedCrossEdge e a ha b := by
  constructor
  · intro hf
    by_cases haf : a ∈ f.val
    · obtain ⟨b,hab,rfl⟩ := edge_pair_of_mem f a haf
      have hb : b ∈ e.val := by
        have ht := hf (show b ∈ (pairEdge a b hab).val by simp [pairEdge])
        simpa [edgeVertexTriangle,Ne.symm hab] using ht
      exact Or.inr ⟨⟨b,hb⟩,rfl⟩
    · left
      apply Subtype.ext
      apply eq_of_subset_of_card_le
      · intro b hb
        have ht := hf hb
        rcases (mem_insert.mp ht) with rfl | he
        · exact (haf hb).elim
        · exact he
      · simp [e.property,f.property]
  · rintro (rfl | ⟨b,rfl⟩)
    · exact origin_incident_edgeVertexTriangle _ _ _
    · exact cross_incident_edgeVertexTriangle _ _ _ b

theorem monochromatic_edgeVertexTriangle_iff
    (χ : Coloring V) (c : Color) (e : Edge V) (a : V) (ha : a ∉ e.val) :
    Monochromatic χ c (edgeVertexTriangle e a ha) ↔
      χ e = c ∧ ∀ b : e.val, χ (attachedCrossEdge e a ha b) = c := by
  constructor
  · intro h
    exact ⟨h e (origin_incident_edgeVertexTriangle e a ha),
      fun b => h _ (cross_incident_edgeVertexTriangle e a ha b)⟩
  · rintro ⟨he,hcross⟩ f hf
    rcases (incident_edgeVertexTriangle_iff e f a ha).mp hf with rfl | ⟨b,rfl⟩
    · exact he
    · exact hcross b

theorem attachedCrossEdge_ne_origin (e : Edge V) (a : V) (ha : a ∉ e.val)
    (b : e.val) : attachedCrossEdge e a ha b ≠ e := by
  intro h
  apply ha
  have ht : a ∈ (attachedCrossEdge e a ha b).val := by simp [attachedCrossEdge,pairEdge]
  simpa [h] using ht

end Jacobson.Pentagon

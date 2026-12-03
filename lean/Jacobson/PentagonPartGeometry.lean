import Jacobson.PentagonGraphGeometry
import Mathlib.Tactic

namespace Jacobson.Pentagon
open Finset

variable {V A : Type*} [DecidableEq V] [DecidableEq A]

def mapEdge (f : A ↪ V) (e : Edge A) : Edge V :=
  ⟨e.val.map f,by simp [e.property]⟩

theorem mapEdge_injective (f : A ↪ V) : Function.Injective (mapEdge f) := by
  intro e g h
  apply Subtype.ext
  have ht := congrArg Subtype.val h
  exact Finset.map_injective f ht

@[simp] theorem mem_mapEdge (f : A ↪ V) (e : Edge A) (x : V) :
    x ∈ (mapEdge f e).val ↔ ∃ a ∈ e.val, f a = x := by
  exact mem_map

def ClassInternal {L : Type*} (label : V → L) (e : Edge V) : Prop :=
  ∀ x ∈ e.val, ∀ y ∈ e.val, label x = label y

theorem origin_class_internal {L : Type*} (label : V → L) (i : L)
    (e : Edge V) (he : ∀ x ∈ e.val, label x = i) : ClassInternal label e := by
  intro x hx y hy
  exact (he x hx).trans (he y hy).symm

theorem attachedCross_not_class_internal {L : Type*}
    (label : V → L) (i : L) (e : Edge V) (a : V) (ha : a ∉ e.val)
    (he : ∀ x ∈ e.val, label x = i) (hai : label a ≠ i) (b : e.val) :
    ¬ ClassInternal label (attachedCrossEdge e a ha b) := by
  intro h
  have hcolor := h a (by simp [attachedCrossEdge,pairEdge]) b.val
    (by simp [attachedCrossEdge,pairEdge])
  exact hai (hcolor.trans (he _ b.property))

theorem internal_incident_attached_iff {L : Type*}
    (label : V → L) (i : L) (e f : Edge V) (a : V) (ha : a ∉ e.val)
    (he : ∀ x ∈ e.val, label x = i) (hai : label a ≠ i)
    (hf : ClassInternal label f) :
    Incident f (edgeVertexTriangle e a ha) ↔ f = e := by
  rw [incident_edgeVertexTriangle_iff]
  constructor
  · rintro (h | ⟨b,rfl⟩)
    · exact h
    · exact (attachedCross_not_class_internal label i e a ha he hai b hf).elim
  · exact Or.inl

theorem pairEdge_eq_iff {x y a b : V} (hxy : x ≠ y) (hab : a ≠ b) :
    pairEdge x y hxy = pairEdge a b hab ↔
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  rw [Subtype.ext_iff]
  change ({x,y} : Finset V) = {a,b} ↔ _
  simpa only [← Finset.coe_inj,Finset.coe_insert,Finset.coe_singleton] using
    (Set.pair_eq_pair_iff (x := x) (y := y) (z := a) (w := b))

theorem pair_incident_attached_iff
    (e : Edge V) (a : V) (ha : a ∉ e.val) (x y : V) (hxy : x ≠ y) :
    Incident (pairEdge x y hxy) (edgeVertexTriangle e a ha) ↔
      pairEdge x y hxy = e ∨ (a = x ∧ y ∈ e.val) ∨ (a = y ∧ x ∈ e.val) := by
  rw [incident_edgeVertexTriangle_iff]
  constructor
  · rintro (h | ⟨b,hb⟩)
    · exact Or.inl h
    · rcases (pairEdge_eq_iff hxy _).mp hb with ⟨hxa,hyb⟩ | ⟨hxb,hya⟩
      · exact Or.inr (Or.inl ⟨hxa.symm,hyb.symm ▸ b.property⟩)
      · exact Or.inr (Or.inr ⟨hya.symm,hxb.symm ▸ b.property⟩)
  · rintro (h | ⟨hax,hy⟩ | ⟨hay,hx⟩)
    · exact Or.inl h
    · subst a
      exact Or.inr ⟨⟨y,hy⟩,rfl⟩
    · subst a
      refine Or.inr ⟨⟨x,hx⟩,?_⟩
      exact pairEdge_symm x y hxy

def partEmbedding (P : Fin 5 → Type*) (i : Fin 5) : P i ↪ Σ j, P j :=
  ⟨Sigma.mk i,by intro a b h; simpa using h⟩

@[simp] theorem partEmbedding_label (P : Fin 5 → Type*) (i : Fin 5) (a : P i) :
    (partEmbedding P i a).fst = i := rfl

end Jacobson.Pentagon

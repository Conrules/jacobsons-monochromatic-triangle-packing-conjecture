import Jacobson.PentagonGraphTransport
import Mathlib.Tactic

namespace Jacobson.Pentagon
open Finset
noncomputable section
variable {A V W : Type*} [DecidableEq A] [DecidableEq V] [DecidableEq W]

theorem mapEdge_trans (f : A ↪ V) (g : V ↪ W) (e : Edge A) :
    mapEdge (f.trans g) e = mapEdge g (mapEdge f e) := by
  apply Subtype.ext
  exact (Finset.map_map _ _ _).symm

theorem mapTriangle_trans (f : A ↪ V) (g : V ↪ W) (t : Triangle A) :
    mapTriangle (f.trans g) t = mapTriangle g (mapTriangle f t) := by
  apply Subtype.ext
  exact (Finset.map_map _ _ _).symm

theorem mapEdge_equiv_inverse (f : A ≃ V) (e : Edge V) :
    mapEdge f.toEmbedding (mapEdge f.symm.toEmbedding e) = e := by
  rw [← mapEdge_trans]
  have hi : f.symm.toEmbedding.trans f.toEmbedding = Function.Embedding.refl V := by
    ext x
    simp
  rw [hi]
  apply Subtype.ext
  simp [mapEdge]

theorem classInternal_map_iff {L K : Type*}
    (f : A ↪ V) (labelA : A → L) (labelV : V → K)
    (hlabel : ∀ a b, labelV (f a) = labelV (f b) ↔ labelA a = labelA b) (e : Edge A) :
    ClassInternal labelV (mapEdge f e) ↔ ClassInternal labelA e := by
  constructor
  · intro h a ha b hb
    apply (hlabel a b).mp
    exact h (f a) ((mem_mapEdge _ _ _).mpr ⟨a,ha,rfl⟩)
      (f b) ((mem_mapEdge _ _ _).mpr ⟨b,hb,rfl⟩)
  · intro h x hx y hy
    obtain ⟨a,ha,rfl⟩ := (mem_mapEdge _ _ _).mp hx
    obtain ⟨b,hb,rfl⟩ := (mem_mapEdge _ _ _).mp hy
    exact (hlabel a b).mpr (h a ha b hb)

end
end Jacobson.Pentagon

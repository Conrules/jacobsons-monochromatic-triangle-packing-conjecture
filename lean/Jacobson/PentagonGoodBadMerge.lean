import Jacobson.PentagonGoodFamily
import Jacobson.PentagonBadCapacity
import Jacobson.PentagonGraphClassTransport
import Mathlib.Tactic

namespace Jacobson.Pentagon
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable (P Q : Fin 5 → Type*)
  [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)] [∀ i, Nonempty (P i)]
  [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)] [∀ i, Nonempty (Q i)]
variable (B : Type*) [Fintype B] [DecidableEq B]

def liftGoodEmbedding (g : (Σ i, Q i) ≃ (Σ i, P i)) : (Σ i, Q i) ↪ BadModel.Vertex P B :=
  g.toEmbedding.trans (BadModel.goodEmbedding P B)

def liftedGoodColoring (χ : Coloring (BadModel.Vertex P B))
    (g : (Σ i, Q i) ≃ (Σ i, P i)) : Coloring (SigmaModel.Vertex Q) :=
  fun e => χ (mapEdge (liftGoodEmbedding P Q B g) e)

/-- Combining actual good and bad triangle families uses three edge
classes: good internal, good cross, and edges touching a bad vertex. -/
theorem combine_good_and_bad
    (χ : Coloring (BadModel.Vertex P B)) (c : Color)
    (g : (Σ i, Q i) ≃ (Σ i, P i))
    (hclass : ∀ x y : Σ i, Q i, (g x).fst = (g y).fst ↔ x.fst = y.fst)
    (hcap : (∑ i, SigmaModel.internalDensity Q (liftedGoodColoring P Q B χ g) c i) ≤ (11/4 : ℝ))
    (s error R : ℝ) (hs : 0 < s) (hR : 0 ≤ R)
    (hminP : ∀ i, s ≤ (Fintype.card (P i) : ℝ))
    (hminQ : ∀ i, s ≤ SigmaModel.partSize Q i)
    (hratio : ∀ i, SigmaModel.partSize Q i/SigmaModel.partSize Q (i+1) ≤ R ∧
      SigmaModel.partSize Q (i+1)/SigmaModel.partSize Q i ≤ R)
    (hwrong : ∀ i x, SigmaModel.wrongAuxCount Q (liftedGoodColoring P Q B χ g) c i x ≤ error)
    (hloss : 2*(773/1000 : ℝ)*error/s < 1)
    (hreserve : (R*(773/1000 : ℝ))/(1-2*(773/1000 : ℝ)*error/s)+(Fintype.card B : ℝ)/s ≤ 1) :
    ∃ w : Triangle (BadModel.Vertex P B) → ℝ, IsFractionalPacking χ c w ∧
      packingMass w =
        (∑ i, ((SigmaModel.internalEdges Q (liftedGoodColoring P Q B χ g) c i).card : ℝ))+
        BadModel.badTotal P B χ s c := by
  let f := liftGoodEmbedding P Q B g
  let χQ := liftedGoodColoring P Q B χ g
  obtain ⟨D⟩ := SigmaModel.allocation_exists Q χQ c hcap
  let I := SigmaModel.CandidateIndex Q χQ c
  let J := B × (BadModel.Sample P × RootPair)
  let gt : I → Triangle (BadModel.Vertex P B) := fun i =>
    mapTriangle f (SigmaModel.indexedTriangle Q χQ c i)
  let gm : I → ℝ := SigmaModel.indexedWeight Q χQ c D
  let bt : J → Triangle (BadModel.Vertex P B) := fun j => BadModel.badTriangle P B j.1 j.2.1 j.2.2
  let bm : J → ℝ := fun j => BadModel.badMass P B χ s c j.1 j.2.1 j.2.2
  have hbLoad (e : Edge (BadModel.Vertex P B)) :
      (∑ j : J, if Incident e (bt j) then bm j else 0) = BadModel.badLoad P B χ s c e := by
    simp only [J,bt,bm,Fintype.sum_prod_type]
    rfl
  have hlabel (x y : SigmaModel.Vertex Q) :
      BadModel.vertexLabel P B (f x) = BadModel.vertexLabel P B (f y) ↔ x.fst = y.fst := by
    change some (g x).fst = some (g y).fst ↔ _
    simpa only [Option.some.injEq] using hclass x y
  let triangle : I ⊕ J → Triangle (BadModel.Vertex P B) := Sum.elim gt bt
  let mass : I ⊕ J → ℝ := Sum.elim gm bm
  refine ⟨transportedWeights triangle mass,?_,?_⟩
  · apply transported_fractional_packing χ c triangle mass
    · intro i
      cases i with
      | inl i => exact SigmaModel.normalizedWeight_nonnegative Q χQ c D s error hs hminQ hwrong hloss i.1 i.2
      | inr j => exact BadModel.badMass_nonnegative P B χ s hs.le c j.1 j.2.1 j.2.2
    · intro i hi
      cases i with
      | inl i =>
          exact monochromatic_map f χ c _
            (SigmaModel.normalizedWeight_monochromatic Q χQ c D i.1 i.2 hi)
      | inr j => exact BadModel.badMass_monochromatic P B χ s c j.1 j.2.1 j.2.2 hi
    · intro edge
      simp only [triangle,mass,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
      change (∑ i : I, if Incident edge (gt i) then gm i else 0)+
        (∑ j : J, if Incident edge (bt j) then bm j else 0) ≤ 1
      rw [hbLoad]
      by_cases hp : ∃ e : Edge (SigmaModel.Vertex Q), mapEdge f e = edge
      · obtain ⟨e,rfl⟩ := hp
        by_cases he : ClassInternal Sigma.fst e
        · have hg : (∑ i : I, if Incident (mapEdge f e) (gt i) then gm i else 0) ≤ 1 := by
            simpa only [gt,gm,incident_map_iff] using
              SigmaModel.normalizedWeight_internal Q χQ c D s error hs hminQ hwrong hloss e he
          have he' := (classInternal_map_iff f Sigma.fst (BadModel.vertexLabel P B) hlabel e).mpr he
          rw [BadModel.internal_load_zero P B χ s c _ he']
          simpa using hg
        · have hg : (∑ i : I, if Incident (mapEdge f e) (gt i) then gm i else 0) ≤
              (R*(773/1000 : ℝ))/(1-2*(773/1000 : ℝ)*error/s) := by
            simpa only [gt,gm,incident_map_iff] using
              SigmaModel.normalizedWeight_cross Q χQ c D s error hs hminQ hwrong hloss R hR hratio e he
          have hb : BadModel.badLoad P B χ s c (mapEdge f e) ≤ (Fintype.card B : ℝ)/s := by
            change BadModel.badLoad P B χ s c
              (mapEdge (g.toEmbedding.trans (BadModel.goodEmbedding P B)) e) ≤ _
            rw [mapEdge_trans]
            exact BadModel.good_image_bound P B χ s hs hminP c _
          linarith only [hg,hb,hreserve]
      · have hg : (∑ i : I, if Incident edge (gt i) then gm i else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          apply if_neg
          intro hi
          exact hp (edge_preimage_of_incident f edge (SigmaModel.indexedTriangle Q χQ c i) hi)
        have hgood : ¬ ∃ e : Edge (BadModel.Good P), mapEdge (BadModel.goodEmbedding P B) e = edge := by
          rintro ⟨e,he⟩
          apply hp
          refine ⟨mapEdge g.symm.toEmbedding e,?_⟩
          change mapEdge (g.toEmbedding.trans (BadModel.goodEmbedding P B)) (mapEdge g.symm.toEmbedding e) = edge
          rw [mapEdge_trans,mapEdge_equiv_inverse]
          exact he
        rw [hg,zero_add]
        exact BadModel.off_good_capacity P B χ s hs hminP c edge hgood
  · rw [transported_mass]
    simp only [mass,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    have hg := SigmaModel.indexedWeight_total Q χQ c D s error hs hminQ hwrong hloss
    have hb : (∑ j : J, bm j) = BadModel.badTotal P B χ s c := by
      simp only [J,bm,Fintype.sum_prod_type]
      rfl
    change (∑ i : I, gm i)+(∑ j : J, bm j) = _
    rw [hb]
    exact congrArg (fun a => a+BadModel.badTotal P B χ s c) hg

end
end Jacobson.Pentagon

import Jacobson.PentagonReindex
import Mathlib.Data.Nat.Choose.Cast

namespace Jacobson.Pentagon
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 2000000

variable (P : Fin 5 → Type*) [∀ i,Fintype (P i)] [∀ i,DecidableEq (P i)]
variable (B : Type*) [Fintype B] [DecidableEq B]

def goodColoring (χ : Coloring (BadModel.Vertex P B)) : Coloring (SigmaModel.Vertex P) :=
  fun e => χ (mapEdge (BadModel.goodEmbedding P B) e)

theorem reindexed_internal_edges (χ : Coloring (BadModel.Vertex P B))
    (σ : Fin 5 ≃ Fin 5) (c : Color) (i : Fin 5) :
    SigmaModel.internalEdges (fun i => P (σ i))
      (liftedGoodColoring P (fun i => P (σ i)) B χ (reindexClasses P σ)) c i =
      SigmaModel.internalEdges P (goodColoring P B χ) c (σ i) := by
  have he (e : Edge (P (σ i))) :
      mapEdge (liftGoodEmbedding P (fun i => P (σ i)) B (reindexClasses P σ))
        (mapEdge (partEmbedding (fun i => P (σ i)) i) e) =
      mapEdge (BadModel.goodEmbedding P B) (mapEdge (partEmbedding P (σ i)) e) := by
    rw [← mapEdge_trans,← mapEdge_trans]
    congr 1
  ext e
  simp only [SigmaModel.internalEdges,mem_filter,mem_univ,true_and]
  change χ _ = c ↔ χ _ = c
  rw [he]

theorem reindexed_internal_card_sum (χ : Coloring (BadModel.Vertex P B))
    (σ : Fin 5 ≃ Fin 5) (c : Color) :
    (∑ i,((SigmaModel.internalEdges (fun i => P (σ i))
      (liftedGoodColoring P (fun i => P (σ i)) B χ (reindexClasses P σ)) c i).card:ℝ)) =
      ∑ i,((SigmaModel.internalEdges P (goodColoring P B χ) c i).card:ℝ) := by
  simp_rw [reindexed_internal_edges]
  exact σ.sum_comp (fun i => ((SigmaModel.internalEdges P (goodColoring P B χ) c i).card:ℝ))

theorem reindexed_internal_density_sum (χ : Coloring (BadModel.Vertex P B))
    (σ : Fin 5 ≃ Fin 5) (c : Color) :
    (∑ i,SigmaModel.internalDensity (fun i => P (σ i))
      (liftedGoodColoring P (fun i => P (σ i)) B χ (reindexClasses P σ)) c i) =
      ∑ i,SigmaModel.internalDensity P (goodColoring P B χ) c i := by
  unfold SigmaModel.internalDensity SigmaModel.partSize
  simp_rw [reindexed_internal_edges]
  exact σ.sum_comp (fun i => 2*((SigmaModel.internalEdges P (goodColoring P B χ) c i).card:ℝ)/
    (Fintype.card (P i):ℝ)^2)

theorem internal_color_card_sum (χ : Coloring (SigmaModel.Vertex P)) (i : Fin 5) :
    ((SigmaModel.internalEdges P χ .red i).card:ℝ)+
      ((SigmaModel.internalEdges P χ .blue i).card:ℝ) =
        (Fintype.card (P i):ℝ)*((Fintype.card (P i):ℝ)-1)/2 := by
  have hb : SigmaModel.internalEdges P χ .blue i =
      univ.filter (fun e : Edge (P i) => ¬ χ (mapEdge (partEmbedding P i) e) = .red) := by
    ext e
    cases h : χ (mapEdge (partEmbedding P i) e) <;> simp [SigmaModel.internalEdges,h]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Edge (P i))))
    (fun e => χ (mapEdge (partEmbedding P i) e) = .red)
  rw [← hb] at h
  change (SigmaModel.internalEdges P χ .red i).card+(SigmaModel.internalEdges P χ .blue i).card = _ at h
  rw [card_univ,Fintype.card_finset_len] at h
  have hc : ((SigmaModel.internalEdges P χ .red i).card:ℝ)+
      ((SigmaModel.internalEdges P χ .blue i).card:ℝ) = ((Fintype.card (P i)).choose 2:ℝ) := by
    exact_mod_cast h
  rw [hc,Nat.cast_choose_two]

theorem internal_color_total (χ : Coloring (SigmaModel.Vertex P)) :
    (∑ i,((SigmaModel.internalEdges P χ .red i).card:ℝ))+
      (∑ i,((SigmaModel.internalEdges P χ .blue i).card:ℝ)) =
        (∑ i,(Fintype.card (P i):ℝ)^2)/2-(∑ i,(Fintype.card (P i):ℝ))/2 := by
  rw [← Finset.sum_add_distrib]
  simp_rw [internal_color_card_sum]
  simp_rw [mul_sub,mul_one,← pow_two]
  rw [← Finset.sum_div,Finset.sum_sub_distrib]
  ring

end
end Jacobson.Pentagon

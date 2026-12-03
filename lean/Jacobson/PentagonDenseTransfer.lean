
import Jacobson.PentagonCleanupCount
import Jacobson.PentagonHardPacking
import Jacobson.PentagonDensePacking
import Jacobson.PentagonLocalParameters

/-! Reindex both colors by the same five-cycle construction, and transport
the easy-branch packing back to the original graph. -/
namespace Jacobson.Pentagon.Cleanup

open Finset SigmaModel
open scoped BigOperators

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (χ : Coloring V) (label : V → Fin 5) (γ : ℝ)

theorem adjacentWrong_card_le (c : Color) :
    let P := Part χ label γ
    let B := Bad χ label γ
    let g := reindexClasses P (colorOrder c)
    let Q := fun i => P (colorOrder c i)
    ((adjacentWrong Q (liftedGoodColoring P Q B (splitColor χ label γ) g) c).card : ℝ) ≤
      finalWrongTotal χ label γ := by
  classical
  intro P B g Q
  let E := adjacentWrong Q (liftedGoodColoring P Q B (splitColor χ label γ) g) c
  let J := wrongCrossEdges (goodColor χ label γ) Sigma.fst
  have hsub : E.image (mapEdge g.toEmbedding) ⊆ J := by
    intro e he
    obtain ⟨e',hm,rfl⟩ := mem_image.mp he
    have H := (mem_filter.mp hm).2
    obtain ⟨bad,i,x,y,rfl⟩ := H
    have hne := (colorOrder c).injective.ne (Ne.symm (next_ne i))
    have hxy : (g (⟨i,x⟩ : SigmaModel.Vertex Q)) ≠ (g ⟨i+1,y⟩) := fun h => hne (congrArg Sigma.fst h)
    have hmap : mapEdge g.toEmbedding (adjacentEdge Q i x y) =
        pairEdge (g ⟨i,x⟩) (g ⟨i+1,y⟩) hxy := by
      apply Subtype.ext
      simp [mapEdge,adjacentEdge,pairEdge]
    have hcol : goodColor χ label γ (pairEdge (g ⟨i,x⟩) (g ⟨i+1,y⟩) hxy) ≠ c := by
      rw [← hmap]
      unfold goodColor
      rw [← mapEdge_trans]
      exact bad
    rw [hmap]
    apply (wrongCross_pair_iff (goodColor χ label γ) Sigma.fst _ _ hxy).2
    exact ⟨hne,by rwa [show BadModel.templateColor (g ⟨i,x⟩).1 (g ⟨i+1,y⟩).1 = c
      from colorOrder_next_template c i]⟩
  have H := card_le_card hsub
  rw [card_image_of_injective _ (mapEdge_injective _)] at H
  exact (show (E.card:ℝ) ≤ (J.card:ℝ) by exact_mod_cast H).trans_eq (goodWrongEdges_count χ label γ)

private theorem split_card_sum :
    (∑ i, (Fintype.card (Part χ label γ i):ℝ)) + (Fintype.card (Bad χ label γ):ℝ) =
      (Fintype.card V:ℝ) := by
  have h := Fintype.card_congr (splitEquiv χ label γ)
  rw [Fintype.card_sum,Fintype.card_sigma] at h
  exact_mod_cast h

local notation "size" => ((Fintype.card V : ℕ) : ℝ)

/-- The high-density branch works for either orientation of the template. -/
theorem packing_dense_from_cleanup {u δ H : ℝ}
    (hBounds : Bounds χ label u δ γ H) (hN : 0 < size)
    (hS : 0 < goodMin u H)
    (hComparison : (1/20:ℝ) <
      goodMin u H * (1-(5-11/4)*goodMax u H)/2-δ-H^2)
    (c : Color)
    (hDensity : (11/4:ℝ) <
      ∑ i, internalDensity (fun i => Part χ label γ (colorOrder c i))
        (liftedGoodColoring (Part χ label γ) (fun i => Part χ label γ (colorOrder c i))
          (Bad χ label γ) (splitColor χ label γ) (reindexClasses (Part χ label γ) (colorOrder c))) c i) :
    ∃ w : Triangle V → ℝ, IsFractionalPacking χ c w ∧ size^2/20 ≤ packingMass w := by
  classical
  let P := Part χ label γ
  let B := Bad χ label γ
  let g := reindexClasses P (colorOrder c)
  let Q := fun i => P (colorOrder c i)
  let s := goodMin u H*size
  let m : ℝ := Fintype.card B
  let a := goodMax u H
  let L := (δ+H^2)*size^2
  let J := liftedGoodColoring P Q B (splitColor χ label γ) g
  have hs : 0 < s := mul_pos hS hN
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have h₁ (i : Fin 5) : s ≤ partSize Q i := by
    change (1/5-u-H)*size ≤ (Fintype.card (Part χ label γ (colorOrder c i)):ℝ)
    rw [card_part]
    exact (hBounds.sizes _).1
  have h₂ (i : Fin 5) : partSize Q i ≤ a*size-m := by
    change (Fintype.card (Part χ label γ (colorOrder c i)):ℝ) ≤
      (1/5+u+H)*size-(Fintype.card B:ℝ)
    rw [card_part,card_bad]
    exact (hBounds.sizes _).2
  let : ∀ i, Nonempty (Q i) := fun i => Fintype.card_pos_iff.mp (by
    have h : (0:ℝ) < (Fintype.card (Q i):ℝ) := hs.trans_le (h₁ i)
    exact_mod_cast h)
  have hA : 0 ≤ a*size-m := (hs.trans_le ((h₁ 0).trans (h₂ 0))).le
  have hsum : (∑ i, partSize Q i) = size-m := by
    change (∑ i,(Fintype.card (P (colorOrder c i)):ℝ)) = _
    rw [(colorOrder c).sum_comp (fun i => (Fintype.card (P i):ℝ))]
    linarith only [split_card_sum χ label γ]
  have hw : ((adjacentWrong Q J c).card:ℝ) ≤ L := by
    have hcount := adjacentWrong_card_le χ label γ c
    have hbase := hBounds.totalWrongBound
    rw [← card_bad] at hbase
    have hBad : m ≤ H*size := by simpa only [m,B,card_bad] using hBounds.badCount
    have hb : 0 ≤ H*size-m := sub_nonneg.mpr hBad
    have hp : (H*size-m)^2 ≤ (H*size)^2 := by gcongr; linarith only [hm]
    exact hcount.trans (hbase.trans (by dsimp [L]; nlinarith only [hp]))
  have htarget : size^2/20 ≤ (s/2)*(1-(5-11/4)*a)*size-L := by
    have h := mul_le_mul_of_nonneg_right hComparison.le (sq_nonneg size)
    dsimp [s,a,L]
    nlinarith only [h]
  obtain ⟨w,hw',hP⟩ := packing_of_density_gt Q J c hm hs.le hA h₁ h₂ hsum
    (by norm_num : (11/4:ℝ) ≤ 4) hDensity.le hw htarget
  obtain ⟨w',hw'',hmass⟩ := embed_fractional_packing (liftGoodEmbedding P Q B g)
    (splitColor χ label γ) c w hw'
  obtain ⟨w'',hfinal,hMass⟩ := embed_fractional_packing (splitEquiv χ label γ).toEmbedding χ c w' hw''
  exact ⟨w'',hfinal,hP.trans_eq (hMass.trans hmass).symm⟩

end

end Jacobson.Pentagon.Cleanup


import Jacobson.PentagonCleanupHard
import Jacobson.PentagonCleanupCount
import Jacobson.PentagonCleanupHardNumerics

namespace Jacobson.Pentagon.Cleanup
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option Elab.async false
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem packing_of_clean_low_densities (χ : Coloring V) (label : V → Fin 5)
    (u δ γ H : ℝ) (hn : 0 < (Fintype.card V:ℝ))
    (hs₀ : 0 < goodMin u H) (ha₀ : 0 < goodMax u H) (hδ : 0 ≤ δ)
    (hden₀ : 0 < goodMin u H-2*(773/1000:ℝ)*(γ+H))
    (huniform : ∀ b : ℝ,0 ≤ b → b ≤ H →
      0 < reserveMargin u γ H (773/1000) b ∧ 0 < paymentMargin u δ γ H b)
    (hbounds : Bounds χ label u δ γ H)
    (hcap : ∀ c : Color,(∑ i,SigmaModel.internalDensity (Part χ label γ)
      (goodColor χ label γ) c i) ≤ (11/4:ℝ)) :
    ∃ c : Color,∃ w : Triangle V → ℝ,IsFractionalPacking χ c w ∧
      (Fintype.card V:ℝ)^2/20-(Fintype.card V:ℝ)/4 ≤ packingMass w := by
  classical
  let P := Part χ label γ
  let B := Bad χ label γ
  let n := (Fintype.card V:ℝ)
  let b := (Fintype.card B:ℝ)
  let a₀ := goodMax u H
  let s₀ := goodMin u H
  have hsize (i : Fin 5) : s₀*n ≤ (Fintype.card (P i):ℝ) ∧
      (Fintype.card (P i):ℝ) ≤ a₀*n-b := by
    change goodMin u H*(Fintype.card V:ℝ) ≤ (Fintype.card (Part χ label γ i):ℝ) ∧
      (Fintype.card (Part χ label γ i):ℝ) ≤ goodMax u H*(Fintype.card V:ℝ)-
        (Fintype.card (Bad χ label γ):ℝ)
    rw [card_part,card_bad]
    exact hbounds.sizes i
  have hpositive (i : Fin 5) : 0 < (Fintype.card (P i):ℝ) :=
    (mul_pos hs₀ hn).trans_le (hsize i).1
  have hNonempty : ∀ i,Nonempty (P i) := fun i =>
    Fintype.card_pos_iff.mp (by exact_mod_cast hpositive i)
  letI : ∀ i,Nonempty (P i) := hNonempty
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image (univ : Finset (Fin 5))
    (fun i => (Fintype.card (P i):ℝ)) univ_nonempty
  let s := (Fintype.card (P i):ℝ)
  have hmin (j : Fin 5) : s ≤ (Fintype.card (P j):ℝ) := hi j (mem_univ _)
  have hs : 0 < s := hpositive i
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hA : 0 ≤ a₀*n-b := (Nat.cast_nonneg (Fintype.card (P i))).trans (hsize i).2
  have hbn : 0 ≤ b/n := div_nonneg hb hn.le
  have hbnH : b/n ≤ H := by
    apply (div_le_iff₀ hn).2
    change (Fintype.card (Bad χ label γ):ℝ) ≤ H*(Fintype.card V:ℝ)
    rw [card_bad]
    exact hbounds.badCount
  have hU := huniform (b/n) hbn hbnH
  have hW : BadModel.totalWrongCount P B (splitColor χ label γ) ≤ δ*n^2+(H*n-b)^2 := by
    change BadModel.totalWrongCount (Part χ label γ) (Bad χ label γ) (splitColor χ label γ) ≤
      δ*(Fintype.card V:ℝ)^2+(H*(Fintype.card V:ℝ)-(Fintype.card (Bad χ label γ):ℝ))^2
    rw [totalWrongCount_eq,card_bad]
    exact hbounds.totalWrongBound
  have hNumeric := scaled_hard_conditions n s b
    (BadModel.totalWrongCount P B (splitColor χ label γ)) s₀ a₀ (γ+H) γ H δ (773/1000)
    hn hs₀ (by norm_num) hb (hsize i).1 hA hδ
    (by dsimp only [s₀]; nlinarith only [hden₀,hbn])
    hU.1 hU.2 hW
  let R := (a₀*n-b)/s
  have hR : 0 ≤ R := div_nonneg hA hs.le
  have hratio (j k : Fin 5) : (Fintype.card (P j):ℝ)/(Fintype.card (P k):ℝ) ≤ R := by
    calc
      _ ≤ (a₀*n-b)/(Fintype.card (P k):ℝ) :=
        div_le_div_of_nonneg_right (hsize j).2 (hpositive k).le
      _ ≤ _ := div_le_div_of_nonneg_left hA hs (hmin k)
  have hcap' (c : Color) :
      (∑ i,SigmaModel.internalDensity (fun i => P (colorOrder c i))
        (liftedGoodColoring P (fun i => P (colorOrder c i)) B (splitColor χ label γ)
          (reindexClasses P (colorOrder c))) c i) ≤ (11/4:ℝ) := by
    rw [reindexed_internal_density_sum P B (splitColor χ label γ) (colorOrder c) c]
    exact hcap c
  have hwrong (c : Color) (j : Fin 5) (x : P (colorOrder c j)) :
      SigmaModel.wrongAuxCount (fun i => P (colorOrder c i))
        (liftedGoodColoring P (fun i => P (colorOrder c i)) B (splitColor χ label γ)
          (reindexClasses P (colorOrder c))) c j x ≤ (γ+H)*n-b := by
    have hg := hbounds.goodDegreeBound x.val (colorOrder c j) x.property
    have hg' : goodDegree χ label γ x.val (colorOrder c j) ≤ (γ+H)*n-b := by
      simpa only [B,b,n,card_bad] using hg
    exact (reindexed_wrongAuxCount_le χ label γ c j x).trans hg'
  have hbad (bad : B) (j : Fin 5) :
      ((γ-H)/a₀)*(a₀*n) ≤ BadModel.rawMismatch P B (splitColor χ label γ) bad j := by
    rw [rawMismatch_eq]
    have he : ((γ-H)/a₀)*(a₀*n) = (γ-H)*n := by
      have ha : a₀ ≠ 0 := ha₀.ne'
      field_simp [ha]
    rw [he]
    exact hbounds.badDegreeBound bad.val bad.property j
  have hmax (j : Fin 5) : (Fintype.card (P j):ℝ) ≤ a₀*n := by
    linarith only [(hsize j).2,hb]
  have hAttain : ∃ j,(Fintype.card (P j):ℝ) = s := ⟨i,rfl⟩
  obtain ⟨c,w,hw,hMass⟩ := @hard_branch_packing P (fun j => inferInstance)
    (fun j => inferInstance) hNonempty B inferInstance inferInstance (splitColor χ label γ)
    s (a₀*n) ((γ-H)/a₀) ((γ+H)*n-b) R hs (mul_pos ha₀ hn) hR hmin
    hmax hAttain hratio hcap' hwrong hbad
    hNumeric.1 hNumeric.2.1 hNumeric.2.2
  obtain ⟨w',hw',heq⟩ := embed_fractional_packing (splitEquiv χ label γ).toEmbedding χ c w hw
  have hcard : (∑ j,(Fintype.card (P j):ℝ))+b = n := by
    have hc := Fintype.card_congr (splitEquiv χ label γ)
    simp only [BadModel.Vertex,Fintype.card_sum,Fintype.card_sigma] at hc
    dsimp only [P,B,b,n]
    exact_mod_cast hc
  rw [hcard] at hMass
  refine ⟨c,w',hw',?_⟩
  rw [heq]
  change n^2/20-n/4 ≤ packingMass w
  linarith only [hMass,hcard,hb]

end
end Jacobson.Pentagon.Cleanup

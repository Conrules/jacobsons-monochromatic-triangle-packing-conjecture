
import Jacobson.PentagonCleanupStats

/-! Reassign exceptional vertices and remove the vertices that are far from
every template class. No assumptions on the colors within the five parts
are used. -/
namespace Jacobson.Pentagon.Cleanup

open Finset

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (χ : Coloring V) (label : V → Fin 5) (threshold : ℝ)

local notation "size" => ((Fintype.card V : ℕ) : ℝ)

def exceptional : Finset V :=
  univ.filter (fun x => threshold * size < wrongDegree χ label x (label x))

theorem mem_exceptional (x : V) :
    x ∈ exceptional χ label threshold ↔ threshold*size < wrongDegree χ label x (label x) := by
  simp [exceptional]

def cleanLabel (x : V) : Option (Fin 5) :=
  if x ∈ exceptional χ label threshold then
    if h : ∃ i, wrongDegree χ label x i ≤ threshold*size then some h.choose else none
  else some (label x)

theorem cleanLabel_good {x : V} {i : Fin 5} (h : cleanLabel χ label threshold x = some i) :
    wrongDegree χ label x i ≤ threshold*size := by
  unfold cleanLabel at h
  split at h
  · split at h
    · rename_i hs
      rw [← Option.some.inj h]
      exact hs.choose_spec
    · contradiction
  · rename_i hn
    have hi := Option.some.inj h
    rw [← hi]
    exact le_of_not_gt (fun hh => hn ((mem_exceptional χ label threshold x).2 hh))

theorem cleanLabel_bad {x : V} (h : cleanLabel χ label threshold x = none) (i : Fin 5) :
    threshold*size < wrongDegree χ label x i := by
  unfold cleanLabel at h
  split at h
  · split at h
    · contradiction
    · rename_i hn
      exact lt_of_not_ge (fun hh => hn ⟨i,hh⟩)
  · contradiction

theorem cleanLabel_normal {x : V} (h : x ∉ exceptional χ label threshold) :
    cleanLabel χ label threshold x = some (label x) := if_neg h

theorem cleanLabel_some_ne_old {x : V} {i : Fin 5} (h : x ∈ exceptional χ label threshold)
    (hi : cleanLabel χ label threshold x = some i) : i ≠ label x := by
  intro h'
  exact ((mem_exceptional χ label threshold x).1 h).not_ge
    (h' ▸ cleanLabel_good χ label threshold hi)

def reassigned : Finset V :=
  (exceptional χ label threshold).filter fun x => (cleanLabel χ label threshold x).isSome

def bad : Finset V := univ.filter fun x => cleanLabel χ label threshold x = none

def originalPart (i : Fin 5) : Finset V := univ.filter fun x => label x = i

def goodPart (i : Fin 5) : Finset V := univ.filter fun x => cleanLabel χ label threshold x = some i

theorem mem_reassigned (x : V) :
    x ∈ reassigned χ label threshold ↔ x ∈ exceptional χ label threshold ∧
      ∃ i, cleanLabel χ label threshold x = some i := by
  cases h : cleanLabel χ label threshold x <;> simp [reassigned,h]

theorem mem_bad (x : V) : x ∈ bad χ label threshold ↔ cleanLabel χ label threshold x = none := by
  simp [bad]

theorem bad_subset_exceptional :
    bad χ label threshold ⊆ exceptional χ label threshold := by
  intro x hx
  by_contra h
  have he := (cleanLabel_normal χ label threshold h).symm.trans ((mem_bad χ label threshold x).1 hx)
  simp at he

theorem reassigned_and_bad :
    (reassigned χ label threshold).card + (bad χ label threshold).card =
      (exceptional χ label threshold).card := by
  have h_union : reassigned χ label threshold ∪ bad χ label threshold = exceptional χ label threshold := by
    ext x
    rw [mem_union,mem_reassigned,mem_bad]
    constructor
    · rintro (⟨hx,_⟩|hx)
      · exact hx
      · exact bad_subset_exceptional χ label threshold ((mem_bad χ label threshold x).2 hx)
    · intro hx
      cases h : cleanLabel χ label threshold x with
      | none => exact Or.inr rfl
      | some i => exact Or.inl ⟨hx,i,rfl⟩
  have h_dis : Disjoint (reassigned χ label threshold) (bad χ label threshold) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨_,i,hi⟩ := (mem_reassigned χ label threshold x).1 hx
    have hb := (mem_bad χ label threshold x).1 hy
    have he := hi.symm.trans hb
    simp at he
  rw [← card_union_of_disjoint h_dis,h_union]

theorem goodPart_compare (i : Fin 5) :
    (originalPart label i).card ≤ (goodPart χ label threshold i).card +
      (exceptional χ label threshold).card ∧
    (goodPart χ label threshold i).card ≤ (originalPart label i).card +
      (reassigned χ label threshold).card := by
  constructor
  · have hs : originalPart label i ⊆ goodPart χ label threshold i ∪ exceptional χ label threshold := by
      intro x hx
      by_cases he : x ∈ exceptional χ label threshold
      · exact mem_union.mpr (Or.inr he)
      · have hl : label x = i := by simpa [originalPart] using hx
        exact mem_union.mpr (Or.inl (by simp [goodPart, cleanLabel_normal χ label threshold he,hl]))
    exact (card_le_card hs).trans (card_union_le _ _)
  · have hs : goodPart χ label threshold i ⊆ originalPart label i ∪ reassigned χ label threshold := by
      intro x hx
      have hc : cleanLabel χ label threshold x = some i := by simpa [goodPart] using hx
      by_cases he : x ∈ exceptional χ label threshold
      · exact mem_union.mpr (Or.inr ((mem_reassigned χ label threshold x).2 ⟨he,i,hc⟩))
      · have hl := Option.some.inj ((cleanLabel_normal χ label threshold he).symm.trans hc)
        exact mem_union.mpr (Or.inl (by simp [originalPart,hl]))
    exact (card_le_card hs).trans (card_union_le _ _)

def goodError (x y : V) (i : Fin 5) : ℝ :=
  match cleanLabel χ label threshold y with
  | some j => mismatch χ x y i j
  | none => 0

def goodDegree (x : V) (i : Fin 5) : ℝ := ∑ y, goodError χ label threshold x y i

theorem goodDegree_compare (x : V) (i : Fin 5) :
    wrongDegree χ label x i - ((exceptional χ label threshold).card:ℝ) ≤
      goodDegree χ label threshold x i ∧
    goodDegree χ label threshold x i ≤
      wrongDegree χ label x i + ((reassigned χ label threshold).card:ℝ) := by
  have hp (y : V) :
      mismatch χ x y i (label y) - indicator (exceptional χ label threshold) y ≤
        goodError χ label threshold x y i ∧
      goodError χ label threshold x y i ≤
        mismatch χ x y i (label y) + indicator (reassigned χ label threshold) y := by
    by_cases he : y ∈ exceptional χ label threshold
    · rw [show indicator (exceptional χ label threshold) y = 1 by simp [indicator,he]]
      cases h : cleanLabel χ label threshold y with
      | none =>
        have ho := mismatch_box χ x y i (label y)
        have hn := indicator_nonneg (reassigned χ label threshold) y
        simp only [goodError,h]
        constructor <;> linarith only [ho.1,ho.2,hn]
      | some j =>
        have ho := mismatch_box χ x y i (label y)
        have hn := mismatch_box χ x y i j
        have hr := (mem_reassigned χ label threshold y).2 ⟨he,j,h⟩
        simp only [goodError,h,indicator,if_pos hr]
        constructor <;> linarith only [ho.1,ho.2,hn.1,hn.2]
    · have h := cleanLabel_normal χ label threshold he
      have hr : y ∉ reassigned χ label threshold := fun h =>
        he ((mem_reassigned χ label threshold y).1 h).1
      simp [goodError,h,indicator,he,hr]
  constructor
  · have H := sum_le_sum (s := univ) (fun y _ => (hp y).1)
    rwa [sum_sub_distrib,sum_indicator] at H
  · have H := sum_le_sum (s := univ) (fun y _ => (hp y).2)
    rwa [sum_add_distrib,sum_indicator] at H

theorem exceptional_card_le
    (γ H δ : ℝ) (hγ : 0 < γ) (hH : 0 ≤ H) (hH' : H < γ)
    (hδ : 2*δ < γ^2) (hδ' : δ ≤ γ*H-H^2/2)
    (hn : 0 < size) (hwrong : wrongTotal χ label ≤ δ*size^2) :
    (((exceptional χ label γ).card : ℕ) : ℝ) ≤ H*size := by
  let A := exceptional χ label γ
  let a : ℝ := A.card
  have hlo : γ*size*a ≤ ∑ x ∈ A, wrongDegree χ label x (label x) := by
    have h := sum_le_sum (s := A) (fun x hx => ((mem_exceptional χ label γ x).1 hx).le)
    simpa only [sum_const,nsmul_eq_mul,a,mul_comm (γ*size)] using h
  obtain ⟨htwo,hone⟩ := exceptional_charge χ label A
  change a ≤ H*size
  have h₁ : γ*size*a ≤ 2*δ*size^2 := by linarith only [hlo,htwo,hwrong]
  have h₂ : γ*size*a ≤ δ*size^2+a^2/2 := by linarith only [hlo,hone,hwrong]
  have ha : a < γ*size := by
    by_contra! h
    have z := mul_le_mul_of_nonneg_left h (show 0 ≤ γ*size by positivity)
    have w := mul_lt_mul_of_pos_right hδ (sq_pos_of_pos hn)
    nlinarith only [h₁,z,w]
  have hHN := mul_lt_mul_of_pos_right hH' hn
  by_contra! hnA
  have hh := mul_le_mul_of_nonneg_right hδ' (sq_nonneg size)
  have s : 0 < γ*size-(a+H*size)/2 := by linarith only [ha,hHN]
  nlinarith only [h₂,hh,mul_pos (sub_pos.mpr hnA) s]

end

end Jacobson.Pentagon.Cleanup


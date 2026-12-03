
import Jacobson.PentagonCleanupBounds
import Jacobson.PentagonBadDistance
import Jacobson.PentagonBadCapacity
import Jacobson.PentagonSigmaWeights
import Jacobson.PentagonGraphClassTransport
import Jacobson.FiniteEmbedding

/-! The exceptional-point split as actual finite vertex types, with the
original coloring transported along the canonical equivalence. -/
namespace Jacobson.Pentagon.Cleanup

open Finset FiniteEmbedding
open scoped BigOperators

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (χ : Coloring V) (label : V → Fin 5) (γ : ℝ)

abbrev Part (i : Fin 5) := {x : V // cleanLabel χ label γ x = some i}
abbrev Bad := {x : V // cleanLabel χ label γ x = none}

theorem card_part (i : Fin 5) :
    Fintype.card (Part χ label γ i) = (goodPart χ label γ i).card := by
  apply Fintype.card_ofFinset (goodPart χ label γ i)

theorem card_bad :
    Fintype.card (Bad χ label γ) = (bad χ label γ).card := by
  apply Fintype.card_ofFinset (bad χ label γ)


private def splitVal : BadModel.Vertex (Part χ label γ) (Bad χ label γ) → V :=
  Sum.elim (fun y => y.2.1) Subtype.val

private theorem splitVal_bijective : Function.Bijective (splitVal χ label γ) := by
  constructor
  · rintro (⟨i,x⟩|x) (⟨j,y⟩|y) h
    · change x.val = y.val at h
      have hi := Option.some.inj (x.property.symm.trans (h ▸ y.property))
      subst j
      have he : x = y := Subtype.ext h
      subst y
      rfl
    · change x.val = y.val at h
      have he := x.property.symm.trans (h ▸ y.property)
      simp at he
    · change x.val = y.val at h
      have he := x.property.symm.trans (h ▸ y.property)
      simp at he
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro x
    cases h : cleanLabel χ label γ x with
    | none => exact ⟨Sum.inr ⟨x,h⟩,rfl⟩
    | some i => exact ⟨Sum.inl ⟨i,⟨x,h⟩⟩,rfl⟩

def splitEquiv : BadModel.Vertex (Part χ label γ) (Bad χ label γ) ≃ V :=
  Equiv.ofBijective (splitVal χ label γ) (splitVal_bijective χ label γ)

def splitColor : Coloring (BadModel.Vertex (Part χ label γ) (Bad χ label γ)) :=
  fun e => χ (mapEdge (splitEquiv χ label γ).toEmbedding e)

theorem mapped_pair {A W : Type*} [DecidableEq A] [DecidableEq W]
    (g : A ↪ W) (a b : A) (h : a ≠ b) :
    mapEdge g (pairEdge a b h) = pair (g a) (g b) (g.injective.ne h) := by
  apply Subtype.ext
  simp [mapEdge,pairEdge,pair]

theorem goodDegree_sums (x : V) (i : Fin 5) :
    goodDegree χ label γ x i = ∑ j, ∑ y : Part χ label γ j, mismatch χ x y.1 i j := by
  unfold goodDegree
  rw [← (splitEquiv χ label γ).sum_comp]
  simp only [Fintype.sum_sum_type,Fintype.sum_sigma,splitEquiv,Equiv.ofBijective_apply,splitVal,Sum.elim_inl,Sum.elim_inr]
  have ha (j : Fin 5) (y : Part χ label γ j) :
      goodError χ label γ x y.1 i = mismatch χ x y.1 i j := by
    simp only [goodError,y.property]
  have hb (y : Bad χ label γ) : goodError χ label γ x y.1 i = 0 := by
    simp only [goodError,y.property]
  simp only [ha,hb,sum_const_zero,add_zero]

theorem rawMismatch_eq (x : Bad χ label γ) (i : Fin 5) :
    BadModel.rawMismatch (Part χ label γ) (Bad χ label γ) (splitColor χ label γ) x i =
      goodDegree χ label γ x.val i := by
  rw [goodDegree_sums]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro y _
  have hne : x.val ≠ y.val := by
    intro h
    have hh := x.property.symm.trans (h ▸ y.property)
    simp at hh
  by_cases h : j = i
  · subst j
    simp [mismatch,hne]
  · change (if j = i then (0:ℝ) else if _ then 0 else 1) = _
    rw [if_neg h]
    unfold BadModel.attachmentBits BadModel.badGoodEdge splitColor
    rw [mapped_pair]
    simp only [BadModel.colorBit_eq_template,mismatch,dif_pos hne]
    change (if χ (pair x.val y.val hne) = BadModel.templateColor i j then 0 else 1) = _
    split_ifs <;> simp_all

def goodColor : Coloring (SigmaModel.Vertex (Part χ label γ)) :=
  fun e => splitColor χ label γ (mapEdge (BadModel.goodEmbedding _ _) e)

private theorem next_prev_template : ∀ i : Fin 5,
    BadModel.templateColor i (i-1) = .red ∧ BadModel.templateColor i (i+1) = .red := by decide

theorem red_wrongAuxCount_le (i : Fin 5) (x : Part χ label γ i) :
    SigmaModel.wrongAuxCount (Part χ label γ) (goodColor χ label γ) .red i x ≤
      goodDegree χ label γ x.val i := by
  rw [goodDegree_sums]
  let f (j : Fin 5) := ∑ y : Part χ label γ j, mismatch χ x.val y.val i j
  have hf (j : Fin 5) : 0 ≤ f j := sum_nonneg fun y _ => (mismatch_box χ _ _ _ _).1
  have hbound : f (i-1)+f (i+1) ≤ ∑ j, f j := by
    have hsub := sum_le_sum_of_subset_of_nonneg (show ({i-1,i+1}:Finset (Fin 5)) ⊆ univ
      from subset_univ _) (fun j _ _ => hf j)
    simpa only [sum_insert ((fun hh => SigmaModel.prev_ne_next i (mem_singleton.mp hh))),sum_singleton] using hsub
  refine le_trans ?_ hbound
  apply le_of_eq
  unfold SigmaModel.wrongAuxCount
  rw [Fintype.sum_sum_type]
  have point (a : SigmaModel.PartAux (Part χ label γ) i) :
      (if goodColor χ label γ (SigmaModel.crossToAux (Part χ label γ) i x a) = .red then (0:ℝ) else 1) =
      mismatch χ x.val (SigmaModel.auxiliaryVertex (Part χ label γ) i a).2.val i
        (SigmaModel.auxiliaryVertex (Part χ label γ) i a).1 := by
    let q := SigmaModel.auxiliaryVertex (Part χ label γ) i a
    have hj := SigmaModel.auxiliary_label_ne (Part χ label γ) i a
    have hn : x.val ≠ q.2.val := by
      intro h
      exact hj (Option.some.inj (q.2.property.symm.trans (h ▸ x.property)))
    have htemplate : BadModel.templateColor i q.1 = .red := by
      cases a
      · exact (next_prev_template i).1
      · exact (next_prev_template i).2
    unfold goodColor SigmaModel.crossToAux splitColor
    rw [← mapEdge_trans,mapped_pair,mismatch,dif_pos hn,htemplate]
    change (if χ (pair q.2.val x.val hn.symm) = .red then (0:ℝ) else 1) = _
    rw [pair_symm hn.symm]
    change (if χ (pair x.val q.2.val hn) = .red then 0 else 1) =
      (if i ≠ q.1 ∧ χ (pair x.val q.2.val hn) ≠ .red then 1 else 0)
    have hiq : i ≠ q.1 := (show q.1 ≠ i from hj).symm
    by_cases he : χ (pair x.val q.2.val hn) = .red <;> simp [hiq,he]
  simp only [point, f, SigmaModel.auxiliaryVertex,Sum.elim_inl,Sum.elim_inr]

end

end Jacobson.Pentagon.Cleanup


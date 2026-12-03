
import Jacobson.PentagonCleanupTransport

/-! Counting unordered cross-part errors in the canonical split. -/
namespace Jacobson.Pentagon.Cleanup

open Finset FiniteEmbedding
open scoped BigOperators

noncomputable section

private def orientation (p : RootPair × Bool) : Fin 5 × Fin 5 :=
  if p.2 then p.1.val.swap else p.1.val

private theorem orientation_injective : Function.Injective orientation := by decide

private theorem orientation_image :
    (univ.image orientation : Finset (Fin 5 × Fin 5)) =
      univ.filter (fun p : Fin 5 × Fin 5 => p.1 ≠ p.2) := by decide

theorem sum_rootPairs (f : Fin 5 → Fin 5 → ℝ) (hs : ∀ i j, f i j = f j i)
    (hd : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = 2*(∑ p : RootPair, f p.val.1 p.val.2) := by
  let g (p : Fin 5 × Fin 5) := f p.1 p.2
  have htotal : (∑ q : RootPair × Bool, g (orientation q)) = ∑ p : Fin 5 × Fin 5, g p := by
    rw [← sum_image orientation_injective.injOn,orientation_image,sum_filter]
    apply sum_congr rfl
    rintro ⟨i,j⟩ _
    by_cases h : i=j
    · subst j
      simp [g,hd]
    · simp [h]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at htotal
  have he (p : RootPair) : (∑ b : Bool, g (orientation (p,b))) = 2*g p.val := by
    rw [Fintype.sum_bool]
    change f p.val.2 p.val.1 + f p.val.1 p.val.2 = _
    rw [hs p.val.2 p.val.1]
    unfold g
    ring
  simp only [he,← mul_sum] at htotal
  exact htotal.symm

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (χ : Coloring V) (label : V → Fin 5) (γ : ℝ)

private def pairMismatch (i j : Fin 5) : ℝ :=
  ∑ x : Part χ label γ i, ∑ y : Part χ label γ j, mismatch χ x.val y.val i j

private theorem pairMismatch_symm (i j : Fin 5) :
    pairMismatch χ label γ i j = pairMismatch χ label γ j i := by
  unfold pairMismatch
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  exact mismatch_symm χ _ _ _ _

private theorem pairMismatch_self (i : Fin 5) : pairMismatch χ label γ i i = 0 := by
  have h (x y : Part χ label γ i) : mismatch χ x.val y.val i i = 0 := by
    simp [mismatch]
  simp [pairMismatch,h]

private theorem pairMismatch_eq (p : RootPair) :
    pairMismatch χ label γ p.val.1 p.val.2 =
      BadModel.wrongPairCount (Part χ label γ) (Bad χ label γ) (splitColor χ label γ) p := by
  have hij : p.val.1 ≠ p.val.2 := BadModel.rootPair_ne p
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have hn : x.val ≠ y.val := by
    intro h
    exact hij (Option.some.inj (x.property.symm.trans (h ▸ y.property)))
  rw [mismatch,dif_pos hn]
  unfold splitColor BadModel.fixedPairEdge BadModel.goodPairEdge
  rw [mapped_pair]
  change (if p.val.1 ≠ p.val.2 ∧ χ (pair x.val y.val hn) ≠ BadModel.templateColor p.val.1 p.val.2
      then (1:ℝ) else 0) = (if χ (pair x.val y.val hn) = BadModel.templateColor p.val.1 p.val.2 then 0 else 1)
  by_cases h : χ (pair x.val y.val hn) = BadModel.templateColor p.val.1 p.val.2 <;> simp [h,hij]

theorem totalWrongCount_eq :
    BadModel.totalWrongCount (Part χ label γ) (Bad χ label γ) (splitColor χ label γ) =
      finalWrongTotal χ label γ := by
  unfold finalWrongTotal
  have hinner (x : V) :
      (∑ y, finalMismatch χ label γ x y) =
      match cleanLabel χ label γ x with
      | some i => goodDegree χ label γ x i
      | none => 0 := by
    cases h : cleanLabel χ label γ x <;> simp [finalMismatch,h,goodDegree]
  rw [show (∑ x, ∑ y, finalMismatch χ label γ x y) =
    ∑ x, (match cleanLabel χ label γ x with | some i => goodDegree χ label γ x i | none => 0)
    from sum_congr rfl fun x _ => hinner x]
  let a (x : V) := match cleanLabel χ label γ x with
      | some i => goodDegree χ label γ x i
      | none => 0
  change _ = (∑ x, a x)/2
  rw [← (splitEquiv χ label γ).sum_comp]
  have h₁ (i : Fin 5) (x : Part χ label γ i) :
    a (splitEquiv χ label γ (Sum.inl ⟨i,x⟩)) = goodDegree χ label γ x.val i := by
      change a x.val = _
      simp [a,x.property]
  have h₂ (x : Bad χ label γ) : a (splitEquiv χ label γ (Sum.inr x)) = 0 := by
    change a x.val = _
    simp [a,x.property]
  simp only [Fintype.sum_sum_type,Fintype.sum_sigma,h₁,h₂,sum_const_zero,add_zero]
  have ht (i : Fin 5) : (∑ x : Part χ label γ i, goodDegree χ label γ x.val i) =
      ∑ j, pairMismatch χ label γ i j := by
    simp_rw [goodDegree_sums]
    rw [sum_comm]
    rfl
  simp only [ht,sum_rootPairs _ (pairMismatch_symm χ label γ) (pairMismatch_self χ label γ),
    pairMismatch_eq]
  unfold BadModel.totalWrongCount
  ring


theorem goodWrongEdges_count :
    ((wrongCrossEdges (goodColor χ label γ) Sigma.fst).card:ℝ) = finalWrongTotal χ label γ := by
  let G := goodColor χ label γ
  have hp (i j : Fin 5) (x : Part χ label γ i) (y : Part χ label γ j) :
      mismatch G (Sigma.mk i x) (Sigma.mk j y) i j = mismatch χ x.val y.val i j := by
    by_cases h : i=j
    · subst j
      simp [mismatch]
    · have hn : x.val ≠ y.val := by
        intro he
        exact h (Option.some.inj (x.property.symm.trans (he ▸ y.property)))
      have hs : (⟨i,x⟩ : SigmaModel.Vertex (Part χ label γ)) ≠ ⟨j,y⟩ := fun e => h (congrArg Sigma.fst e)
      simp only [mismatch,dif_pos hs,dif_pos hn]
      unfold G goodColor splitColor
      rw [← mapEdge_trans]
      change (if i ≠ j ∧ χ (mapEdge _ (pairEdge _ _ hs)) ≠ _ then (1:ℝ) else 0) = _
      rw [mapped_pair]
      rfl
  have ht : wrongTotal G Sigma.fst = finalWrongTotal χ label γ := by
    unfold wrongTotal wrongDegree finalWrongTotal
    rw [Fintype.sum_sigma]
    simp_rw [Fintype.sum_sigma]
    congr 1
    rw [← (splitEquiv χ label γ).sum_comp]
    simp only [Fintype.sum_sum_type,Fintype.sum_sigma]
    have ha (i : Fin 5) (x : Part χ label γ i) :
        (∑ y, finalMismatch χ label γ (splitEquiv χ label γ (Sum.inl ⟨i,x⟩)) y) =
          goodDegree χ label γ x.val i := by
      apply sum_congr rfl
      intro y _
      change finalMismatch χ label γ x.val y = _
      simp [finalMismatch,x.property]
    have hb (x : Bad χ label γ) :
        (∑ y, finalMismatch χ label γ (splitEquiv χ label γ (Sum.inr x)) y) = 0 := by
      have e (y : V) : finalMismatch χ label γ x.val y = 0 := by
        simp [finalMismatch,x.property]
      change (∑ y, finalMismatch χ label γ x.val y) = 0
      simp [e]
    simp only [ha,hb,sum_const_zero,add_zero,goodDegree_sums]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro y _
    exact hp i j x y
  exact (wrongTotal_eq G Sigma.fst).symm.trans ht

end

end Jacobson.Pentagon.Cleanup


import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Prod

namespace Jacobson.Certificate.InducedPentagon

open scoped BigOperators

/-- For each root assignment accepted by the indicator, summing over the
two independent attachments gives the square of one attachment sum. -/
theorem sum_attachment_product_nonneg {R A V : Type*} [Fintype V]
    (e : (R ⊕ (A ⊕ A)) ≃ Fin 6) (c : (R → V) → Bool)
    (f : (R → V) → (A → V) → ℝ) :
    0 ≤ ∑ u : Fin 6 → V,
      if c (u ∘ e ∘ Sum.inl) then
        f (u ∘ e ∘ Sum.inl) (u ∘ e ∘ Sum.inr ∘ Sum.inl) *
          f (u ∘ e ∘ Sum.inl) (u ∘ e ∘ Sum.inr ∘ Sum.inr)
      else 0 := by
  classical
  letI : Fintype R := Fintype.ofInjective (fun r => e (Sum.inl r))
    (e.injective.comp Sum.inl_injective)
  letI : Fintype A := Fintype.ofInjective (fun a => e (Sum.inr (Sum.inl a)))
    (e.injective.comp (Sum.inr_injective.comp Sum.inl_injective))
  let split : (Fin 6 → V) ≃ ((R → V) × ((A → V) × (A → V))) :=
    ((e.symm.arrowCongr (Equiv.refl V)).trans (Equiv.sumArrowEquivProdArrow R (A ⊕ A) V)).trans
      ((Equiv.refl (R → V)).prodCongr (Equiv.sumArrowEquivProdArrow A A V))
  have separated :
      (∑ u : Fin 6 → V,
        if c (u ∘ e ∘ Sum.inl) then
          f (u ∘ e ∘ Sum.inl) (u ∘ e ∘ Sum.inr ∘ Sum.inl) *
            f (u ∘ e ∘ Sum.inl) (u ∘ e ∘ Sum.inr ∘ Sum.inr)
        else 0) =
      ∑ x : (R → V) × ((A → V) × (A → V)),
        if c x.1 then f x.1 x.2.1 * f x.1 x.2.2 else 0 :=
    Fintype.sum_equiv split _ _ (fun _ => rfl)
  rw [separated, Fintype.sum_prod_type]
  apply Finset.sum_nonneg
  intro root _
  by_cases accepted : c root = true
  · simp only [accepted, if_true]
    rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum]
    exact mul_self_nonneg _
  · simp [accepted]

/-- The unused last draw contributes one identical summand for each
element of the vertex type. -/
theorem sum_ignore_last {V : Type*} [Fintype V] {n : Nat}
    (f : (Fin n → V) → ℝ) :
    (∑ u : Fin (n + 1) → V, f (fun i : Fin n => u i.castSucc)) =
      (Fintype.card V : ℝ) * ∑ a : Fin n → V, f a := by
  classical
  have separated :
      (∑ u : Fin (n + 1) → V, f (fun i : Fin n => u i.castSucc)) =
        ∑ x : V × (Fin n → V), f x.2 :=
    Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) => V)).symm _ _ (fun _ => rfl)
  rw [separated, Fintype.sum_prod_type]
  simp [nsmul_eq_mul]

#print axioms sum_attachment_product_nonneg
#print axioms sum_ignore_last

end Jacobson.Certificate.InducedPentagon

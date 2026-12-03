import Jacobson.CertificatePackedGramPSD
import Mathlib.MeasureTheory.Integral.Prod

namespace Jacobson.Certificate.RootedGram

open MeasureTheory PackedGram
open scoped BigOperators

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def pairScore (n : Nat) (coefficients : List Int) (test : Fin n → Y → Real) (p : Y × Y) :
    Real :=
  ∑ j : Fin n, ∑ i : Fin n,
    (coefficients[n * j.val + i.val]?.getD 0 : Real) * (test i p.1 * test j p.2)

theorem boundedProductsIntegrable (n : Nat) (ν : Measure Y) [IsProbabilityMeasure ν]
    (test : Fin n → Y → Real) (bound : Real) (hb : 0 ≤ bound)
    (hm : ∀ i, Measurable (test i)) (hv : ∀ i y, |test i y| ≤ bound) :
    ∀ i j, Integrable (fun p : Y × Y => test i p.1 * test j p.2) (ν.prod ν) := by
  intro i j
  have measurable : Measurable (fun p : Y × Y => test i p.1 * test j p.2) :=
    ((hm i).comp measurable_fst).mul ((hm j).comp measurable_snd)
  apply Integrable.of_bound measurable.aestronglyMeasurable (bound * bound)
  exact Filter.Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hv _ _) (hv _ _) (abs_nonneg _) hb

/-- Each entry reduces to a product of attachment means. This evaluates an
entire rooted bilinear row in the matrix checked by the certificate. -/
theorem integrate_pairScore (n : Nat) (coefficients : List Int) (ν : Measure Y) [SFinite ν]
    (test : Fin n → Y → Real)
    (integrable : ∀ i j, Integrable (fun p : Y × Y => test i p.1 * test j p.2) (ν.prod ν)) :
    (∫ p, pairScore n coefficients test p ∂ν.prod ν) =
      matrixValue n coefficients (fun i => ∫ y, test i y ∂ν) := by
  let c (j i : Fin n) : Real := (coefficients[n * j.val + i.val]?.getD 0 : Real)
  have term (j i : Fin n) :
      Integrable (fun p : Y × Y => c j i * (test i p.1 * test j p.2)) (ν.prod ν) :=
    (integrable i j).const_mul _
  unfold pairScore matrixValue
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun i _ => term j i)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun i _ => term j i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, integral_prod_mul, mul_assoc]

/-- A verified positive semidefinite Gram matrix gives a nonpositive
constraint after applying the negative sign and a nonnegative root factor. -/
theorem negative_rooted_score_nonpositive (n : Nat) (coefficients : List Int)
    (matrix : ∀ vector, 0 ≤ matrixValue n coefficients vector)
    (μ : Measure X) (ν : X → Measure Y) [∀ x, SFinite (ν x)]
    (test : X → Fin n → Y → Real) (factor : X → Real)
    (nonnegative : ∀ᵐ x ∂μ, 0 ≤ factor x)
    (integrable : ∀ᵐ x ∂μ, ∀ i j,
      Integrable (fun p : Y × Y => test x i p.1 * test x j p.2) ((ν x).prod (ν x))) :
    (∫ x, -(factor x * ∫ p, pairScore n coefficients (test x) p ∂(ν x).prod (ν x)) ∂μ) ≤ 0 := by
  apply integral_nonpos_of_ae
  filter_upwards [nonnegative, integrable] with x hx hi
  rw [integrate_pairScore n coefficients (ν x) (test x) hi]
  exact neg_nonpos.mpr (mul_nonneg hx (matrix _))

end

end Jacobson.Certificate.RootedGram

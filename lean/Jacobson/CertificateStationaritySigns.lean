import Jacobson.EffectiveSupportDegreeGram
import Jacobson.EffectiveSupportSequenceRows

/-! The nonnegative factors on the stationary certificate's degree and
independent variance rows preserve their expected sign. -/
namespace Jacobson.Certificate.Stationarity

open FiniteModel FlagSampling StationaryDegree

variable {V A : Type} [Fintype V] [Fintype A]

theorem linear_degree_test_nonpositive (M : FiniteModel V) (root : A → V)
    (μ test : A → ℝ) (upper : Bool)
    (hμ : ∀ a, 0 ≤ μ a) (htest : ∀ a, 0 ≤ test a)
    (hrow : ∀ a, 0 < μ a →
      CertificateRows (M.rowFee .red (root a)) (M.rowFee .blue (root a))) :
    expect μ (fun a => test a * expect M.vertexMass
      (fun y => if upper then M.weight (root a) y-certificateUpper
        else certificateLower-M.weight (root a) y)) ≤ 0 := by
  have h := linear_degree_slack_square_nonpos M root μ test
    (fun _ (_ : Unit) => 1) (fun _ (_ : Unit) => 1) upper hμ htest hrow
  simpa [expect, productWeight, Fintype.sum_prod_type] using h

theorem quadratic_degree_test_nonpositive (M : FiniteModel V) (root : A → V)
    (μ test : A → ℝ) (signed : Bool)
    (hμ : ∀ a, 0 ≤ μ a) (htest : ∀ a, 0 ≤ test a)
    (hrow : ∀ a, 0 < μ a →
      CertificateRows (M.rowFee .red (root a)) (M.rowFee .blue (root a))) :
    expect μ (fun a => test a * expect (productWeight M.vertexMass M.vertexMass)
      (fun z => if signed then signedAttachment M (root a) z.1 z.2
        else spreadAttachment M (root a) z.1 z.2)) ≤ 0 := by
  have h := quadratic_degree_slack_square_nonpos M root μ test
    (fun _ (_ : Unit) => 1) (fun _ (_ : Unit) => 1) signed hμ htest hrow
  simpa [expect, productWeight, Fintype.sum_prod_type] using h

theorem independent_variance_test_nonpositive (M : FiniteModel V) (μ test : A → ℝ)
    (lower : ℝ) (hμ : ∀ a, 0 ≤ μ a) (htest : ∀ a, 0 ≤ test a)
    (hvariance : lower ≤ M.weightVariance) :
    expect (productWeight μ (productWeight M.vertexMass M.vertexMass))
      (fun p => test p.1 *
        (lower-M.weight p.2.1 p.2.2*(1-M.weight p.2.1 p.2.2))) ≤ 0 := by
  let v := productWeight M.vertexMass M.vertexMass
  let f (p : V × V) := M.weight p.1 p.2 * (1-M.weight p.1 p.2)
  have mass : (∑ p : V × V, v p) = 1 := by
    simp only [v, productWeight, Fintype.sum_prod_type, ← Finset.mul_sum,
      M.vertexMass_total, mul_one]
  have edgeMean : (∑ p : V × V, v p * f p) = M.weightVariance := by
    simp only [v, f, productWeight, Fintype.sum_prod_type, FiniteModel.weightVariance,
      FiniteModel.meanEdge, FlagSampling.expect, EffectiveSupport.variance, Finset.mul_sum,
      mul_assoc]
  have termMean : expect v (fun p => lower-f p) = lower-M.weightVariance := by
    simp only [expect,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,mass,one_mul,edgeMean]
  change expect (productWeight μ v) (fun p => test p.1 * (lower-f p.2)) ≤ 0
  rw [expect_product μ test v (fun p => lower-f p),termMean]
  apply mul_nonpos_of_nonneg_of_nonpos _ (sub_nonpos.mpr hvariance)
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hμ a) (htest a)

#print axioms linear_degree_test_nonpositive
#print axioms quadratic_degree_test_nonpositive
#print axioms independent_variance_test_nonpositive

end Jacobson.Certificate.Stationarity

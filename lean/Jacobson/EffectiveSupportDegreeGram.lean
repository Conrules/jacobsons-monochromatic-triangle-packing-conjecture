
import Jacobson.EffectiveSupportDegreeObservations

/-! Independent copies of a flag give a conditional square even when the
measure of the degree slack uses additional attachment vertices. -/
namespace Jacobson.FlagSampling

open Finset

theorem conditional_slack_square_nonpos {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (μ test : A → ℝ) (ν : A → B → ℝ) (ρ : A → C → ℝ)
    (slack : A → B → ℝ) (flag : A → C → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (htest : ∀ a, 0 ≤ test a)
    (hslack : ∀ a, 0 < μ a → expect (ν a) (slack a) ≤ 0) :
    expect μ (fun a => test a * expect (productWeight (ν a) (productWeight (ρ a) (ρ a)))
      (fun z => slack a z.1 * (flag a z.2.1 * flag a z.2.2))) ≤ 0 := by
  have hMean (a : A) :
      expect (productWeight (ν a) (productWeight (ρ a) (ρ a)))
        (fun z => slack a z.1 * (flag a z.2.1 * flag a z.2.2)) =
      expect (ν a) (slack a) * (expect (ρ a) (flag a) * expect (ρ a) (flag a)) :=
    (expect_product (ν a) (slack a) (productWeight (ρ a) (ρ a))
      (fun z => flag a z.1 * flag a z.2)).trans
      (congrArg (fun x => expect (ν a) (slack a) * x) (expect_product (ρ a) (flag a) (ρ a) (flag a)))
  simp only [hMean]
  unfold expect
  apply sum_nonpos
  intro a _
  by_cases hp : 0 < μ a
  · apply mul_nonpos_of_nonneg_of_nonpos (hμ a)
    exact mul_nonpos_of_nonneg_of_nonpos (htest a)
      (mul_nonpos_of_nonpos_of_nonneg (hslack a hp) (mul_self_nonneg _))
  · have hzero : μ a = 0 := le_antisymm (not_lt.mp hp) (hμ a)
    simp [hzero]

end Jacobson.FlagSampling

namespace Jacobson.StationaryDegree

open FlagSampling FiniteModel

variable {V A C : Type} [Fintype V] [Fintype A] [Fintype C] (M : FiniteModel V)

private theorem expect_two_attachments (f : V → V → ℝ) :
    expect (productWeight M.vertexMass M.vertexMass) (fun p => f p.1 p.2) = M.meanEdge f := by
  unfold expect productWeight meanEdge
  rw [Fintype.sum_prod_type]
  simp only [expect,Finset.mul_sum,mul_assoc]

/-- A rooted flag square multiplying either one-attachment degree slack. -/
theorem linear_degree_slack_square_nonpos (root : A → V)
    (μ test : A → ℝ) (ρ : A → C → ℝ) (flag : A → C → ℝ) (upper : Bool)
    (hμ : ∀ a, 0 ≤ μ a) (htest : ∀ a, 0 ≤ test a)
    (hrow : ∀ a, 0 < μ a →
      CertificateRows (M.rowFee .red (root a)) (M.rowFee .blue (root a))) :
    expect μ (fun a => test a * expect (productWeight M.vertexMass (productWeight (ρ a) (ρ a)))
      (fun z => (if upper then M.weight (root a) z.1-certificateUpper
        else certificateLower-M.weight (root a) z.1) * (flag a z.2.1 * flag a z.2.2))) ≤ 0 := by
  refine conditional_slack_square_nonpos μ test (fun _ => M.vertexMass) ρ
    (fun a y => if upper then M.weight (root a) y-certificateUpper
      else certificateLower-M.weight (root a) y) flag hμ htest ?_
  intro a ha
  cases upper
  · simpa only [Bool.false_eq_true,if_false,lower_degree_row_mean,totalRowFee] using sub_nonpos.mpr (hrow a ha).1
  · simpa only [if_true,upper_degree_row_mean,totalRowFee] using sub_nonpos.mpr (hrow a ha).2.1

noncomputable def spreadAttachment (x y z : V) : ℝ :=
  certificateLower*certificateUpper-(certificateLower+certificateUpper)/2*(M.weight x y+M.weight x z)+
    M.weight x y*M.weight x z

noncomputable def signedAttachment (x y z : V) : ℝ :=
  1/25-certificateEta-(1/5)*(M.weight x y+M.weight x z)+
    (1-(if M.color x y=M.color x z then (1:ℝ) else -1)*spread^2)*M.weight x y*M.weight x z

/-- A rooted flag square multiplying either two-attachment degree slack. -/
theorem quadratic_degree_slack_square_nonpos (root : A → V)
    (μ test : A → ℝ) (ρ : A → C → ℝ) (flag : A → C → ℝ) (signed : Bool)
    (hμ : ∀ a, 0 ≤ μ a) (htest : ∀ a, 0 ≤ test a)
    (hrow : ∀ a, 0 < μ a →
      CertificateRows (M.rowFee .red (root a)) (M.rowFee .blue (root a))) :
    expect μ (fun a => test a *
      expect (productWeight (productWeight M.vertexMass M.vertexMass) (productWeight (ρ a) (ρ a)))
        (fun z => (if signed then signedAttachment M (root a) z.1.1 z.1.2
          else spreadAttachment M (root a) z.1.1 z.1.2) * (flag a z.2.1 * flag a z.2.2))) ≤ 0 := by
  refine conditional_slack_square_nonpos μ test (fun _ => productWeight M.vertexMass M.vertexMass)
    ρ (fun a y => if signed then signedAttachment M (root a) y.1 y.2
      else spreadAttachment M (root a) y.1 y.2) flag hμ htest ?_
  intro a ha
  cases signed
  · simp only [Bool.false_eq_true,if_false]
    rw [expect_two_attachments M (spreadAttachment M (root a))]
    unfold spreadAttachment
    rw [spread_degree_row_mean]
    exact (hrow a ha).2.2.1
  · simp only [if_true]
    rw [expect_two_attachments M (signedAttachment M (root a))]
    unfold signedAttachment
    rw [signed_degree_row_mean]
    exact sub_nonpos.mpr (hrow a ha).2.2.2

end Jacobson.StationaryDegree


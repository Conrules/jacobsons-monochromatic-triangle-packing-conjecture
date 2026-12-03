import Jacobson.EffectiveSupportVarianceObjective
import Jacobson.CertificateCostMoments

namespace Jacobson.Certificate.Sampling

open MeasureTheory Relabeling Local
open Jacobson.EffectiveSupport
open scoped BigOperators Sym2

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable local instance varianceClassFintype :
    Fintype (MulAction.orbitRel.Quotient SixPermutations SixHosts) := Fintype.ofFinite _

theorem varianceScore_invariant {K : DecoratedSampler Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℝ} (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (threshold : ℝ) (g : SixPermutations) :
    (fun u => varianceScore K threshold (permuteDraw g u)) =ᵐ[Measure.pi fun _ : Slot => μ]
      varianceScore K threshold := by
  filter_upwards [sampled_permutation h g] with u hu
  have he (e : EdgeSlot) :
      K.weight (fullSeed (permuteDraw g u) e.val) = K.weight (fullSeed u (edgePerm g e).val) := by
    rw [← coordinateWeight_valid _ _ e.isLt,← coordinateWeight_valid _ _ (edgePerm g e).isLt]
    exact (hu.2 (edgeAt e.val)).trans (by rw [coordinateWeight,edgePerm_map])
  unfold varianceScore
  simp only [he]
  rw [Equiv.sum_comp (edgePerm g) (fun e : EdgeSlot => variance (K.weight (fullSeed u e.val)))]

/-- Integrating a permutation-invariant score over representatives
requires the weight of its labelled orbit. -/
theorem invariant_score_orbit_sum
    {K : DecoratedSampler Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ}
    (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (rep : MulAction.orbitRel.Quotient SixPermutations SixHosts → SixHosts)
    (valid : Function.LeftInverse Quotient.mk'' rep)
    (test : (Slot → Ω) → ℝ) (hi : Integrable test (Measure.pi fun _ : Slot => μ))
    (hinv : ∀ g : SixPermutations,
      (fun u => test (permuteDraw g u)) =ᵐ[Measure.pi fun _ : Slot => μ] test) :
    (∑ a, (orbitCard (rep a):ℝ)*scoreIntegral K μ (rep a) test) =
      ∫ u, test u ∂(Measure.pi fun _ : Slot => μ) := by
  have he (a : SixHosts) (g : SixPermutations) :
      scoreIntegral K μ a (fun u => test (permuteDraw g u)) = scoreIntegral K μ a test := by
    unfold scoreIntegral
    apply integral_congr_ae
    filter_upwards [hinv g] with u hu
    unfold onHostScore
    split
    · exact hu
    · rfl
  have H := relabelled_score_sum h rep valid test hi
  simp only [he,Finset.sum_const,Finset.card_univ,six_vertex_permutations,nsmul_eq_mul,Nat.cast_ofNat] at H
  have hf (a : MulAction.orbitRel.Quotient SixPermutations SixHosts) :
      (orbitCard (rep a):ℝ)*(720*scoreIntegral K μ (rep a) test) =
        720*((orbitCard (rep a):ℝ)*scoreIntegral K μ (rep a) test) := by ring
  simp only [hf,← Finset.mul_sum] at H
  exact (mul_left_cancel₀ (by norm_num : (720:ℝ) ≠ 0)) H

private def varianceTerms (den : ℤ) (e : EdgeSlot) : SparsePolynomial :=
  [([e.val],-den),([e.val,e.val],den)]

/-- An integer-scaled variance objective. The constant is present on
each host, and every edge contributes one linear and one quadratic term. -/
def variancePolynomial (num den : ℤ) : SparsePolynomial :=
  ([],15*num)::(List.ofFn (varianceTerms den)).flatten

private theorem polynomialValue_flatten (w : ℕ → ℝ) (L : List SparsePolynomial) :
    polynomialValue w L.flatten = (L.map (polynomialValue w)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

theorem variancePolynomial_value (w : ℕ → ℝ) (num den : ℤ) :
    polynomialValue w (variancePolynomial num den) =
      15*(num:ℝ)-(den:ℝ)*∑ e : EdgeSlot, variance (w e.val) := by
  have he (e : EdgeSlot) : polynomialValue w (varianceTerms den e) =
      -(den:ℝ)*variance (w e.val) := by
    simp only [varianceTerms,polynomialValue_cons,polynomialValue_nil,monomialValue,
      List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,add_zero,Int.cast_neg,variance]
    ring
  simp only [variancePolynomial,polynomialValue_cons,monomialValue,List.map_nil,List.prod_nil,mul_one,
    Int.cast_mul,Int.cast_ofNat,polynomialValue_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    he,← Finset.mul_sum]
  ring

private theorem variancePolynomial_score (K : DecoratedSampler Ω) (u : Slot → Ω)
    (num den : ℤ) (hden : (den:ℝ) ≠ 0) :
    polynomialValue (coordinateWeight K u) (variancePolynomial num den) =
      (den:ℝ)*varianceScore K ((num:ℝ)/(den:ℝ)) u := by
  rw [variancePolynomial_value]
  simp only [varianceScore,coordinateWeight_valid _ _ (Fin.isLt _)]
  have hmul : (den:ℝ)*((num:ℝ)/(den:ℝ)) = (num:ℝ) := by field_simp
  nlinarith only [hmul]

private theorem scoreIntegral_const_mul (K : DecoratedSampler Ω) (μ : Measure Ω) (a : SixHosts)
    (d : ℝ) (test : (Slot → Ω) → ℝ) :
    scoreIntegral K μ a (fun u => d*test u) = d*scoreIntegral K μ a test := by
  unfold scoreIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    unfold onHostScore
    split <;> simp_all

/-- Evaluation of the integer polynomial on the orbit-weighted,
color-symmetrized moments has the original variance normalization. -/
theorem class_variance_total
    {K : DecoratedSampler Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ}
    (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (mask : MulAction.orbitRel.Quotient SixPermutations SixHosts → ℕ)
    (catalogue : Function.LeftInverse Quotient.mk'' (fun a => graphOfMask (mask a)))
    (num den : ℤ) (hden : (den:ℝ) ≠ 0) :
    (∑ a, evaluateHostPolynomial (coordinateMoment (classMoment K μ)) (mask a)
      (variancePolynomial num den)) = (den:ℝ)*varianceObjective K μ ((num:ℝ)/(den:ℝ)) := by
  let rep (a : MulAction.orbitRel.Quotient SixPermutations SixHosts) := graphOfMask (mask a)
  let t := (num:ℝ)/(den:ℝ)
  have hK := invariant_score_orbit_sum h rep catalogue (varianceScore K t)
    (varianceScore_integrable K μ t) (varianceScore_invariant h t)
  have hs := Cost.UniversalLower.swap_feasible h
  have hS := invariant_score_orbit_sum hs rep catalogue (varianceScore K.swap t)
    (varianceScore_integrable K.swap μ t) (varianceScore_invariant hs t)
  have he (a : MulAction.orbitRel.Quotient SixPermutations SixHosts) :
      evaluateHostPolynomial (coordinateMoment (classMoment K μ)) (mask a) (variancePolynomial num den) =
        (den:ℝ)*(((orbitCard (rep a):ℝ)*scoreIntegral K μ (rep a) (varianceScore K t)+
          (orbitCard (rep a):ℝ)*scoreIntegral K.swap μ (rep a) (varianceScore K.swap t))/2) := by
    rw [evaluate_classMoment]
    simp_rw [variancePolynomial_score _ _ num den hden,scoreIntegral_const_mul]
    change (orbitCard (rep a):ℝ) * (((den:ℝ)*scoreIntegral K μ (rep a) (varianceScore K t)+
      (den:ℝ)*scoreIntegral K.swap μ (rep a) (varianceScore K.swap t))/2) = _
    ring
  simp only [he,← Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib,hK,hS]
  have hSame : varianceObjective K.swap μ t = varianceObjective K μ t := rfl
  change (den:ℝ)*((varianceObjective K μ t+varianceObjective K.swap μ t)/2) =
    (den:ℝ)*varianceObjective K μ t
  rw [hSame]
  ring

#print axioms variancePolynomial_value
#print axioms class_variance_total

end Jacobson.Certificate.Sampling

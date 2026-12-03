import Jacobson.CertificateCostEquivariant
import Jacobson.CertificateActualPolynomial

/-! On the orbit-weighted host moments, the complete signed fee block is
the average of two expectations on the same weights, one per color
orientation. Each expectation vanishes by independence. -/
namespace Jacobson.Certificate.Cost.UniversalLower

open MeasureTheory Sampling Relabeling Local
open scoped BigOperators Sym2

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable local instance hostType : Fintype SixHosts := Fintype.ofFinite _
noncomputable local instance classType :
    Fintype (MulAction.orbitRel.Quotient SixPermutations SixHosts) := Fintype.ofFinite _

def feeScoreWith (coeff : TestCoefficients) (num den : ℤ) (K : DecoratedSampler Ω) (u : Slot → Ω) : ℝ :=
  polynomialValue (fun e => K.weight (fullSeed u e))
    (hostPolynomial table coeff num den (hostMask K u))

variable (coeff : TestCoefficients) (num den : ℤ)

theorem feeScore_invariant {K : DecoratedSampler Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℝ} (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (g : SixPermutations) :
    (fun u => feeScoreWith coeff num den K (permuteDraw g u)) =ᵐ[Measure.pi fun _ : Slot => μ] feeScoreWith coeff num den K := by
  filter_upwards [sampled_permutation h g] with u hu
  apply feePolynomial_equivariant_for coeff num den g
  · intro e
    obtain ⟨i,j,hd,he,hp⟩ := position_exists e
    have eq : (sampledHost K (permuteDraw g u)).Adj i j ↔
        (sampledHost K u).Adj (g i) (g j) := by
      rw [← hu.1]
      change _ ↔ (sampledHost K (permuteDraw g u)).Adj (g.symm (g i)) (g.symm (g j))
      simp only [Equiv.symm_apply_apply]
    rw [sampledHost_adj _ _ hd,sampledHost_adj _ _ (g.injective.ne hd),
      hp,← edgePerm_position g hd,hp] at eq
    rw [hostMask_testBit _ _ e.isLt,hostMask_testBit _ _ (edgePerm g e).isLt]
    cases h₁ : K.color (fullSeed (permuteDraw g u) e.val) <;>
      cases h₂ : K.color (fullSeed u (edgePerm g e).val) <;> simp_all
  · intro e
    rw [← coordinateWeight_valid _ _ e.isLt,← coordinateWeight_valid _ _ (edgePerm g e).isLt]
    exact (hu.2 (edgeAt e.val)).trans (by rw [coordinateWeight,edgePerm_map])

private theorem edgePerm_one (e : EdgeSlot) : edgePerm (1 : SixPermutations) e = e := by
  apply edgeCatalogEquiv.injective
  apply Subtype.ext
  change edgeAt _ = edgeAt _
  rw [edgePerm_map]
  simp

theorem feeScore_onHost (K : DecoratedSampler Ω) (mask : ℕ) (u : Slot → Ω)
    (h : sampledHost K u = graphOfMask mask) :
    polynomialValue (coordinateWeight K u) (hostPolynomial table coeff num den mask) =
      feeScoreWith coeff num den K u := by
  apply feePolynomial_equivariant_for coeff num den (1 : SixPermutations)
  · intro e
    rw [edgePerm_one]
    exact (bits_eq_of_host_eq h e).symm
  · intro e
    rw [edgePerm_one]
    exact coordinateWeight_valid _ _ e.isLt

theorem evaluate_sampled_fee
    (K : DecoratedSampler Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] (mask : ℕ) :
    evaluateHostPolynomial (coordinateMoment (actualMoment K μ))
      mask (hostPolynomial table coeff num den mask) =
        scoreIntegral K μ (graphOfMask mask) (feeScoreWith coeff num den K) := by
  rw [evaluate_actualMoment]
  unfold scoreIntegral
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    unfold onHostScore
    split
    · rename_i he
      exact feeScore_onHost coeff num den K mask u he
    · rfl

theorem swap_feasible {K : DecoratedSampler Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℝ} (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight) :
    EffectiveSupport.Sampling.FeasibleDecoratedModel μ 1 K.swap.color K.swap.weight where
  color_measurable := K.swap.measurable_color
  weight_measurable := K.swap.measurable_weight
  weight_bound := K.swap.bounded_weight
  symmetric := by filter_upwards [h.symmetric] with u hu; exact ⟨congrArg Bool.not hu.1,hu.2⟩
  cap := Filter.Eventually.of_forall fun _ _ => (K.bounded_weight _).2
  triangle := by
    filter_upwards [h.triangle] with u hu
    dsimp at hu ⊢
    intro h₁ h₂
    have hinj : Function.Injective Bool.not := by intro a b e; cases a <;> cases b <;> simp_all
    exact hu (hinj h₁) (hinj h₂)

theorem edgeFee_swap (K : DecoratedSampler Ω) (c : Bool) (u : FeeSlot → Ω) :
    edgeFee K.swap c u = edgeFee K (!c) u := by
  cases c <;> cases h : K.color (feeSeed u) <;> simp [edgeFee,DecoratedSampler.swap,h]

private theorem sum_fee_over_reps
    {K : DecoratedSampler Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ}
    (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (rep : MulAction.orbitRel.Quotient SixPermutations SixHosts → SixHosts)
    (valid : Function.LeftInverse Quotient.mk'' rep)
    (hi : Integrable (feeScoreWith coeff num den K) (Measure.pi fun _ : Slot => μ)) :
    (∑ a, (orbitCard (rep a):ℝ)*scoreIntegral K μ (rep a) (feeScoreWith coeff num den K)) =
      ∫ u, feeScoreWith coeff num den K u ∂(Measure.pi fun _ : Slot => μ) := by
  have he (a : SixHosts) (g : SixPermutations) :
      scoreIntegral K μ a (fun u => feeScoreWith coeff num den K (permuteDraw g u)) =
        scoreIntegral K μ a (feeScoreWith coeff num den K) := by
    unfold scoreIntegral
    apply integral_congr_ae
    filter_upwards [feeScore_invariant coeff num den h g] with u hu
    unfold onHostScore
    split
    · exact hu
    · rfl
  have H := relabelled_score_sum h rep valid (feeScoreWith coeff num den K) hi
  simp only [he,Finset.sum_const,Finset.card_univ,six_vertex_permutations,nsmul_eq_mul,Nat.cast_ofNat] at H
  have e (a : MulAction.orbitRel.Quotient SixPermutations SixHosts) :
    (orbitCard (rep a):ℝ)*(720*scoreIntegral K μ (rep a) (feeScoreWith coeff num den K)) =
      720*((orbitCard (rep a):ℝ)*scoreIntegral K μ (rep a) (feeScoreWith coeff num den K)) := by ring
  simp_rw [e,← Finset.mul_sum] at H
  exact (mul_left_cancel₀ (by norm_num : (720:ℝ) ≠ 0)) H

/-- The complete fee contribution is zero on actual moments of the same
feasible model. The labelled host catalogue must contain one of each orbit. -/
theorem class_fee_total_zero_with
    {K : DecoratedSampler Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ}
    (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (mask : MulAction.orbitRel.Quotient SixPermutations SixHosts → ℕ)
    (catalogue : Function.LeftInverse Quotient.mk'' (fun a => graphOfMask (mask a)))
    (hCoeff : ∀ c, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |(coeff i c : ℝ)| ≤ C)
    (hfee : ∀ c, (den:ℝ)*(∫ v, edgeFee K c v ∂(Measure.pi fun _ : FeeSlot => μ)) = (num:ℝ))
    (hi : Integrable (feeScoreWith coeff num den K) (Measure.pi fun _ : Slot => μ))
    (hj : Integrable (feeScoreWith coeff num den K.swap) (Measure.pi fun _ : Slot => μ)) :
    (∑ a, evaluateHostPolynomial (coordinateMoment (classMoment K μ)) (mask a)
      (hostPolynomial table coeff num den (mask a))) = 0 := by
  let rep (a : MulAction.orbitRel.Quotient SixPermutations SixHosts) := graphOfMask (mask a)
  have f (K : DecoratedSampler Ω) (m : ℕ) :
      scoreIntegral K μ (graphOfMask m)
          (fun u => polynomialValue (coordinateWeight K u)
            (hostPolynomial table coeff num den m)) =
        scoreIntegral K μ (graphOfMask m) (feeScoreWith coeff num den K) := by
    rw [← evaluate_actualMoment, evaluate_sampled_fee coeff num den]
  have h₁ := (sum_fee_over_reps coeff num den h rep catalogue hi).trans
    (host_polynomial_integral_zero K table coeff num den μ hCoeff hfee)
  have hs (c : Bool) : (den:ℝ)*(∫ v, edgeFee K.swap c v ∂(Measure.pi fun _ : FeeSlot => μ)) =
      (num:ℝ) := by simp_rw [edgeFee_swap]; exact hfee _
  have h₂ := (sum_fee_over_reps coeff num den (swap_feasible h) rep catalogue hj).trans
    (host_polynomial_integral_zero K.swap table coeff num den μ hCoeff hs)
  simp_rw [evaluate_classMoment,f]
  have el (a : MulAction.orbitRel.Quotient SixPermutations SixHosts) :
    (orbitCard (rep a):ℝ) * ((scoreIntegral K μ (rep a) (feeScoreWith coeff num den K) +
      scoreIntegral K.swap μ (rep a) (feeScoreWith coeff num den K.swap))/2) =
      ((orbitCard (rep a):ℝ)*scoreIntegral K μ (rep a) (feeScoreWith coeff num den K) +
       (orbitCard (rep a):ℝ)*scoreIntegral K.swap μ (rep a) (feeScoreWith coeff num den K.swap))/2 := by ring
  change (∑ a,(orbitCard (rep a):ℝ) * ((scoreIntegral K μ (rep a) (feeScoreWith coeff num den K) +
    scoreIntegral K.swap μ (rep a) (feeScoreWith coeff num den K.swap))/2)) = 0
  simp_rw [el]
  rw [← Finset.sum_div,Finset.sum_add_distrib,h₁,h₂]
  norm_num


abbrev feeScore (K : DecoratedSampler Ω) : (Slot → Ω) → ℝ :=
  feeScoreWith signedWeight numerator denominator K

theorem class_fee_total_zero
    {K : DecoratedSampler Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ}
    (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (mask : MulAction.orbitRel.Quotient SixPermutations SixHosts → ℕ)
    (catalogue : Function.LeftInverse Quotient.mk'' (fun a => graphOfMask (mask a)))
    (hfee : ∀ c, (∫ v, edgeFee K c v ∂(Measure.pi fun _ : FeeSlot => μ)) =
      (19999651:ℝ)/200000000)
    (hi : Integrable (feeScore K) (Measure.pi fun _ : Slot => μ))
    (hj : Integrable (feeScore K.swap) (Measure.pi fun _ : Slot => μ)) :
    (∑ a, evaluateHostPolynomial (coordinateMoment (classMoment K μ)) (mask a)
      (hostPolynomial table signedWeight numerator denominator (mask a))) = 0 := by
  apply class_fee_total_zero_with signedWeight numerator denominator h mask catalogue
    signedWeight_bounded _ hi hj
  intro c
  rw [hfee]
  norm_num [numerator,denominator]

end Jacobson.Certificate.Cost.UniversalLower

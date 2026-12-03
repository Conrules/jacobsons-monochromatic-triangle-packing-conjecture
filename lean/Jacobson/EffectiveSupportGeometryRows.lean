import Jacobson.EffectiveSupportFiniteAnchorRows
import Jacobson.EffectiveSupportVarianceObjective
import Jacobson.EffectiveSupportPaddedGeometry

namespace Jacobson.FiniteModel.PentagonRoots

open FlagSampling Finset
open scoped BigOperators

variable {V : Type} [Fintype V] {M : FiniteModel V}

noncomputable def geometryRow (r : PentagonRoots M) (x : V) : ℝ :=
  101-1200000*(if ∀ i, ¬ Pentagon.Clone (r.attachment x) i then 1 else 0)-
    634200*(∑ i, if Pentagon.Clone (r.attachment x) i then r.attachmentRest x i else 0)

noncomputable def normalizedGeometryRow (r : PentagonRoots M) (x : V) : ℝ :=
  2*(1268400+101)-(1268400+101)*r.weightSum-2*1268400*r.attachmentTotal x

noncomputable def conflictGeometryRow (r : PentagonRoots M) (x : V) : ℝ :=
  5*r.normalizedGeometryRow x+2*(1268400+101)*r.conflictWeight

theorem geometryRow_mean (r : PentagonRoots M) :
    expect M.vertexMass r.geometryRow = 101-1200000*r.badMass-634200*r.meanGoodRest := by
  have he (x : V) : M.vertexMass x*r.geometryRow x =
      101*M.vertexMass x-1200000*r.badWeight x-
      634200*(∑ i, r.classWeight i x*r.attachmentRest x i) := by
    have hb : M.vertexMass x*(if ∀ i, ¬ Pentagon.Clone (r.attachment x) i then (1:ℝ) else 0) =
        r.badWeight x := by unfold badWeight; split <;> ring
    have hg : M.vertexMass x*(∑ i, if Pentagon.Clone (r.attachment x) i then r.attachmentRest x i else 0) =
        ∑ i, r.classWeight i x*r.attachmentRest x i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      unfold classWeight
      split <;> ring
    unfold geometryRow
    linarith only [congrArg (fun a : ℝ => 1200000*a) hb,
      congrArg (fun a : ℝ => 634200*a) hg]
  simp only [FlagSampling.expect,he,sum_sub_distrib,← mul_sum,M.vertexMass_total,mul_one]
  rw [sum_comm]
  rfl

private theorem expect_const (a : ℝ) :
    expect M.vertexMass (fun _ => a) = a := by
  simp [FlagSampling.expect,← sum_mul,M.vertexMass_total]

theorem normalizedGeometryRow_mean (r : PentagonRoots M) :
    expect M.vertexMass r.normalizedGeometryRow =
      2*(1268400+101)-(1268400+101)*r.weightSum-2*1268400*r.meanAttachment := by
  let a := 2*(1268400+101)-(1268400+101)*r.weightSum
  let b : ℝ := -(2*1268400)
  have he : r.normalizedGeometryRow = fun x => 1*a+b*r.attachmentTotal x := by
    funext x
    unfold normalizedGeometryRow a b
    ring
  rw [he,expect_linear,expect_const]
  unfold a b meanAttachment
  ring

theorem conflictGeometryRow_mean (r : PentagonRoots M) :
    expect M.vertexMass r.conflictGeometryRow =
      5*(2*(1268400+101)-(1268400+101)*r.weightSum-2*1268400*r.meanAttachment)+
      2*(1268400+101)*r.conflictWeight := by
  let a := 2*(1268400+101)*r.conflictWeight
  have he : r.conflictGeometryRow = fun x => 5*r.normalizedGeometryRow x+1*a := by
    funext x
    unfold conflictGeometryRow a
    ring
  rw [he,expect_linear,expect_const,normalizedGeometryRow_mean,one_mul]

/-- After fixing five actual roots, any nonnegative weight on those roots
localizes each of the three geometry rows, including the square weights. -/
theorem conditional_geometry_rows (r : PentagonRoots M)
    (h : 101 ≤ 1200000*r.badMass+634200*r.meanGoodRest) (test : ℝ) (ht : 0 ≤ test) :
    expect M.vertexMass (fun x => test*r.geometryRow x) ≤ 0 ∧
    expect M.vertexMass (fun x => test*r.normalizedGeometryRow x) ≤ 0 ∧
    expect M.vertexMass (fun x => test*r.conflictGeometryRow x) ≤ 0 := by
  have hmul (f : V → ℝ) : expect M.vertexMass (fun x => test*f x) = test*expect M.vertexMass f := by
    simpa only [zero_mul,add_zero] using expect_linear M.vertexMass f (fun _ => 0) test 0
  obtain ⟨h₁,h₂⟩ := r.normalized_geometry_rows h
  rw [hmul,hmul,hmul,geometryRow_mean,normalizedGeometryRow_mean,conflictGeometryRow_mean]
  exact ⟨mul_nonpos_of_nonneg_of_nonpos ht (by linarith only [h]),
    mul_nonpos_of_nonneg_of_nonpos ht h₁,mul_nonpos_of_nonneg_of_nonpos ht h₂⟩

#print axioms geometryRow_mean
#print axioms conditional_geometry_rows

end Jacobson.FiniteModel.PentagonRoots

namespace Jacobson.FiniteModel

open MeasureTheory Certificate.Sampling
open EffectiveSupport EffectiveSupport.Sampling
open scoped BigOperators

variable {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The lower variance row multiplied by any nonnegative disjoint
four-vertex test on these same finite weighted samples. -/
theorem localized_variance_row_nonpos (M : FiniteModel V) (e : EdgeSlot)
    (φ : (TestSlot → V) → ℝ) (hφ : Measurable φ) (hφ₀ : ∀ u, 0 ≤ φ u)
    (hV : 1/75200 ≤ M.weightVariance) :
    (∫ u : Slot → V, φ (fun i => u (coordinates e (.inl i))) *
      (1/75200-variance (M.sampler.weight (fullSeed u e.val))) ∂seedLaw M.seedMeasure Slot) ≤ 0 := by
  have hv : (∫ a : FeeSlot → V, variance (M.sampler.weight (feeSeed a))
      ∂seedLaw M.seedMeasure FeeSlot) = M.weightVariance := finite_sampler_variance M
  rw [integral_localized_variance M.sampler M.seedMeasure e φ hφ (1/75200),hv]
  exact mul_nonpos_of_nonneg_of_nonpos (integral_nonneg hφ₀) (sub_nonpos.mpr hV)

#print axioms localized_variance_row_nonpos

end Jacobson.FiniteModel

namespace Jacobson.EffectiveSupport.Sampling.SequencePadding

open Filter FlagSampling MomentLimit
open scoped Topology

/-- The three conditional geometry rows hold together on the same padded
counterexample sequence. The original fees remain strictly below a tenth. -/
theorem eventually_conditional_geometry_rows {S : ℕ → Example}
    (P : SequencePadding S) {t : ℝ}
    (hlim : Tendsto (fun n => (S n).model.bothFees) atTop (𝓝 (t,t))) (ht : t < 1/10)
    (pack : Blowup.NearTemplatePacking (53/10000) (505/10000000)) :
    ∀ᶠ n in atTop, ∀ r : FiniteModel.PentagonRoots (P.model n), ∀ test : ℝ, 0 ≤ test →
      expect (P.model n).vertexMass (fun x => test*r.geometryRow x) ≤ 0 ∧
      expect (P.model n).vertexMass (fun x => test*r.normalizedGeometryRow x) ≤ 0 ∧
      expect (P.model n).vertexMass (fun x => test*r.conflictGeometryRow x) ≤ 0 := by
  classical
  filter_upwards [hlim.fst_nhds.eventually_lt_const ht,hlim.snd_nhds.eventually_lt_const ht,P.near_tenth]
    with n hR hB hpad r test htest
  have hc (c : Color) : (S n).model.fee c < 1/10 := by cases c <;> assumption
  have hg := (S n).model.padded_direct_geometry pack hc (P.parameter n) (P.unit_interval n) hpad r
  exact r.conditional_geometry_rows hg test htest

#print axioms eventually_conditional_geometry_rows

end Jacobson.EffectiveSupport.Sampling.SequencePadding


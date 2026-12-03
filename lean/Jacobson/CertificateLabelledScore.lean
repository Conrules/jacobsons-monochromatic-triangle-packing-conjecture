import Jacobson.CertificateFlagOrientedIntegral
import Jacobson.CertificateHostCatalogue
import Jacobson.EffectiveSupportFiniteOrientation

/-! A host-dependent polynomial evaluated before symmetrizing its six
labels can be integrated on the same finite weighted model. -/
namespace Jacobson.Certificate.Sampling

open Flags Orbits Relabeling Local MeasureTheory
open scoped BigOperators Sym2

def LegalLabelledPolynomial (P : Nat → SparsePolynomial) : Prop :=
  ∀ mask term, term ∈ P mask → ∀ e ∈ term.1, e < 15

def labelledHostPolynomial (P : Nat → SparsePolynomial) (mask : Nat) : SparsePolynomial :=
  allPoses.flatMap fun pose =>
    relabelPolynomial pose (P (Cost.extractMask mask pose.edges.toList))

noncomputable def labelledTest {Ω : Type*} [MeasurableSpace Ω]
    (K : DecoratedSampler Ω) (P : Nat → SparsePolynomial) (u : Slot → Ω) : ℝ :=
  polynomialValue (coordinateWeight K u) (P (hostMask K u))

private theorem relabelledLabelledTestOnHost
    {Ω : Type*} [MeasurableSpace Ω]
    {K : DecoratedSampler Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ}
    (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (P : Nat → SparsePolynomial) (legal : LegalLabelledPolynomial P)
    (p : SixPermutations) (mask : Nat) :
    (fun u => onHostScore K (graphOfMask mask)
      (fun v => polynomialValue (coordinateWeight K v)
        (relabelPolynomial (poseOf p) (P (Cost.extractMask mask (poseOf p).edges.toList)))) u)
      =ᵐ[Measure.pi fun _ : Slot => μ]
    (fun u => onHostScore K (graphOfMask mask)
      (fun v => labelledTest K P (permuteDraw p v)) u) := by
  filter_upwards [sampled_permutation h p] with u hperm
  unfold onHostScore
  split
  · rename_i hu
    have hg : sampledHost K (permuteDraw p u) =
        graphOfMask (Cost.extractMask mask (poseOf p).edges.toList) := by
      have hg := hperm.1.trans hu
      have hp := pullback_graph_ofEdges (poseOf p) p (poseOf_edge p) mask
      change p • sampledHost K (permuteDraw p u) = graphOfMask mask at hg
      change p • graphOfMask (Cost.extractMask mask (poseOf p).edges.toList) = graphOfMask mask at hp
      exact MulAction.injective p (hg.trans hp.symm)
    have hn := graphOfMask_inj (hostMask_lt K _)
      (pullback_mask_lt_ofLength (poseOf p) (poseOf_length p) mask) hg
    change polynomialValue (coordinateWeight K u)
      (relabelPolynomial (poseOf p) (P (Cost.extractMask mask (poseOf p).edges.toList))) =
      labelledTest K P (permuteDraw p u)
    unfold labelledTest
    rw [hn, relabelPolynomial_value]
    apply polynomialValue_agree_on
    intro term ht e he
    have valid := legal _ _ ht e he
    obtain ⟨a,b,hab,hEdge⟩ := edges_exhaustive ⟨e,valid⟩
    change edgeBitIndex a b = e at hEdge
    rw [← hEdge, poseOf_edge p (ne_of_lt hab), Option.getD_some]
    rw [coordinateWeight, coordinateWeight, edgeAt_distinct (ne_of_lt hab),
      edgeAt_distinct (p.injective.ne (ne_of_lt hab))]
    simpa only [Sym2.map_mk] using (hperm.2 s(a,b)).symm
  · rfl

private theorem labelled_sum_value (P : Nat → SparsePolynomial) (mask : Nat) (w : Nat → ℝ) :
    polynomialValue w (labelledHostPolynomial P mask) =
      ∑ p : SixPermutations, polynomialValue w (relabelPolynomial (poseOf p)
        (P (Cost.extractMask mask (poseOf p).edges.toList))) := by
  classical
  have flat (poses : List Transport) :
      polynomialValue w (poses.flatMap fun pose =>
        relabelPolynomial pose (P (Cost.extractMask mask pose.edges.toList))) =
        (poses.map fun pose => polynomialValue w
          (relabelPolynomial pose (P (Cost.extractMask mask pose.edges.toList)))).sum := by
    induction poses with
    | nil => rfl
    | cons a as ih =>
      simp only [List.flatMap_cons, polynomialValue_append, List.map_cons, List.sum_cons, ih]
  rw [labelledHostPolynomial,flat,allPoses,List.map_map,← allPermutations_toFinset,
    Finset.sum_list_map_count]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [List.count_eq_one_of_mem allPermutations_nodup (List.mem_toFinset.mp hp),
    one_nsmul, Function.comp_apply]

theorem labelledHostPolynomial_integral
    {Ω : Type*} [MeasurableSpace Ω]
    {K : DecoratedSampler Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ}
    (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (P : Nat → SparsePolynomial) (legal : LegalLabelledPolynomial P) (mask : Nat) :
    scoreIntegral K μ (graphOfMask mask)
      (fun u => polynomialValue (coordinateWeight K u) (labelledHostPolynomial P mask)) =
      ∑ p : SixPermutations, scoreIntegral K μ (graphOfMask mask)
        (fun u => labelledTest K P (permuteDraw p u)) := by
  classical
  let D := (Measure.pi fun _ : Slot => μ)
  let lhs (p : SixPermutations) (u : Slot → Ω) := onHostScore K (graphOfMask mask)
    (fun v => polynomialValue (coordinateWeight K v) (relabelPolynomial (poseOf p)
      (P (Cost.extractMask mask (poseOf p).edges.toList)))) u
  let rhs (p : SixPermutations) (u : Slot → Ω) := onHostScore K (graphOfMask mask)
    (fun v => labelledTest K P (permuteDraw p v)) u
  have hs (p : SixPermutations) : lhs p =ᵐ[D] rhs p :=
    relabelledLabelledTestOnHost h P legal p mask
  have integrable (p : SixPermutations) : Integrable (rhs p) D :=
    (onHostPolynomial_integrable K μ _ _).congr (hs p)
  change (∫ u, _ ∂D) = ∑ p : SixPermutations, ∫ u, rhs p u ∂D
  rw [← integral_finsetSum _ (fun p _ => integrable p)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr hs] with u hu
  simp_rw [← hu]
  by_cases same : sampledHost K u = graphOfMask mask
  · simpa only [lhs, onHostScore, if_pos same] using
      labelled_sum_value P mask (coordinateWeight K u)
  · simp only [lhs, onHostScore, if_neg same, Finset.sum_const_zero]

noncomputable local instance labelledClassType : Fintype HostClass := Fintype.ofFinite _

theorem labelledHostPolynomial_finite_sum
    {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (M : FiniteModel V) (catalogue : CompleteHostCatalogue)
    (P : Nat → SparsePolynomial) (legal : LegalLabelledPolynomial P) :
    (catalogue.masks.map fun m => evaluateHostPolynomial
      (coordinateMoment (classMoment M.sampler M.seedMeasure)) m
      (labelledHostPolynomial P m)).sum =
      360 * ((∫ u, labelledTest M.sampler P u ∂(Measure.pi fun _ : Slot => M.seedMeasure)) +
             (∫ u, labelledTest M.sampler.swap P u ∂(Measure.pi fun _ : Slot => M.seedMeasure))) := by
  let f m := evaluateHostPolynomial
    (coordinateMoment (classMoment M.sampler M.seedMeasure)) m (labelledHostPolynomial P m)
  change (catalogue.masks.map f).sum = _
  rw [catalogue.sum_representatives]
  unfold f
  simp_rw [evaluate_classMoment, labelledHostPolynomial_integral M.sampler_feasible P legal,
    labelledHostPolynomial_integral (Cost.UniversalLower.swap_feasible M.sampler_feasible) P legal]
  simp only [← mul_div_assoc, mul_add]
  rw [← Finset.sum_div, Finset.sum_add_distrib,
    relabelled_score_sum M.sampler_feasible _ catalogue.rep_valid _ .of_finite,
    relabelled_score_sum (Cost.UniversalLower.swap_feasible M.sampler_feasible)
      _ catalogue.rep_valid _ .of_finite]
  ring

#print axioms labelledHostPolynomial_finite_sum

end Jacobson.Certificate.Sampling

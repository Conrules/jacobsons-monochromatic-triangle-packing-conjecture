import Jacobson.CertificateFlagCoordinates
import Jacobson.CertificateActualPolynomial

namespace Jacobson.Certificate.Flags

open Orbits Relabeling Sampling Projected Local MeasureTheory
open scoped BigOperators Sym2

section Samples

variable {Ω : Type*} [MeasurableSpace Ω] {K : DecoratedSampler Ω}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def rootedTest (K : DecoratedSampler Ω) (families : List Family) (u : Slot → Ω) : Real :=
  polynomialValue (coordinateWeight K u) (rootedPolynomial families (hostMask K u))

theorem rootedTest_weight (K : DecoratedSampler Ω) (families : List Family) (u : Slot → Ω)
    (localFactor : ∀ f ∈ families, f.factor.usesRootOnly f.scheme.size) :
    rootedTest K families u =
      polynomialValue (fun e => K.weight (fullSeed u e)) (rootedPolynomial families (hostMask K u)) := by
  unfold rootedTest
  exact polynomialValue_agree_on _ _ _ fun t ht e he =>
    coordinateWeight_valid K u (rootedPolynomial_edges _ _ localFactor t ht e he)

theorem relabelledRootedOnHost_ofEdges {q : Real}
    (feasible : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (families : List Family) (localFactor : ∀ f ∈ families, f.factor.usesRootOnly f.scheme.size)
    (pose : Transport) (p : SixPermutations)
    (mapEdges : ∀ {a b : Fin 6}, a ≠ b → pose.edges[edgeBitIndex a b]? =
      some (edgeBitIndex (p a) (p b)))
    (length : pose.edges.toList.length = 15) (mask : Nat) :
    (fun u => onHostScore K (graphOfMask mask)
      (fun v => polynomialValue (coordinateWeight K v)
        (relabelPolynomial pose (rootedPolynomial families (Cost.extractMask mask pose.edges.toList)))) u)
      =ᵐ[Measure.pi fun _ : Slot => μ]
    (fun u => onHostScore K (graphOfMask mask)
      (fun v => rootedTest K families (permuteDraw p v)) u) := by
  filter_upwards [sampled_permutation feasible p] with u h
  unfold onHostScore
  split
  · rename_i hu
    have hg : sampledHost K (permuteDraw p u) =
        graphOfMask (Cost.extractMask mask pose.edges.toList) := by
      have hg := h.1.trans hu
      have hp := pullback_graph_ofEdges pose p mapEdges mask
      change p • sampledHost K (permuteDraw p u) = graphOfMask mask at hg
      change p • graphOfMask (Cost.extractMask mask pose.edges.toList) = graphOfMask mask at hp
      exact MulAction.injective p (hg.trans hp.symm)
    have hn := graphOfMask_inj (hostMask_lt K _) (pullback_mask_lt_ofLength pose length mask) hg
    change polynomialValue (coordinateWeight K u)
      (relabelPolynomial pose (rootedPolynomial families (Cost.extractMask mask pose.edges.toList))) =
      rootedTest K families (permuteDraw p u)
    unfold rootedTest
    rw [hn, relabelPolynomial_value]
    apply polynomialValue_agree_on
    intro term ht e he
    have valid := rootedPolynomial_edges _ _ localFactor term ht e he
    obtain ⟨a,b,hab,hEdge⟩ := edges_exhaustive ⟨e,valid⟩
    change edgeBitIndex a b = e at hEdge
    rw [← hEdge, mapEdges (ne_of_lt hab), Option.getD_some]
    rw [coordinateWeight, coordinateWeight, edgeAt_distinct (ne_of_lt hab),
      edgeAt_distinct (p.injective.ne (ne_of_lt hab))]
    simpa only [Sym2.map_mk] using (h.2 s(a,b)).symm
  · rfl

theorem relabelledRootedOnHost {q : Real}
    (feasible : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (families : List Family) (localFactor : ∀ f ∈ families, f.factor.usesRootOnly f.scheme.size)
    (pose : Transport) (accepted : pose.check = true) (mask : Nat) :
    (fun u => onHostScore K (graphOfMask mask)
      (fun v => polynomialValue (coordinateWeight K v)
        (relabelPolynomial pose (rootedPolynomial families (Cost.extractMask mask pose.edges.toList)))) u)
      =ᵐ[Measure.pi fun _ : Slot => μ]
    (fun u => onHostScore K (graphOfMask mask)
      (fun v => rootedTest K families (permuteDraw (checkedPermutation pose accepted) v)) u) := by
  apply relabelledRootedOnHost_ofEdges feasible families localFactor pose
    (checkedPermutation pose accepted) (edgeImage_distinct pose accepted)
  rw [← pose.edges_eq accepted, Transport.computedEdges, List.toList_toArray, List.length_map]
  decide

end Samples

end Jacobson.Certificate.Flags

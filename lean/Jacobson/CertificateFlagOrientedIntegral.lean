import Jacobson.CertificateFlagRelabeling
import Mathlib.Data.Fintype.Perm

namespace Jacobson.Certificate.Flags

open Orbits Relabeling Sampling Projected Local MeasureTheory
open scoped BigOperators

def allPermutations : List SixPermutations := permsOfList (List.finRange 6)

theorem allPermutations_nodup : allPermutations.Nodup :=
  nodup_permsOfList (List.nodup_finRange 6)

theorem allPermutations_toFinset : allPermutations.toFinset = Finset.univ := by
  ext p
  simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
  apply mem_permsOfList_of_mem
  intro i _
  exact List.mem_finRange i

def poseOf (g : SixPermutations) : Transport :=
  let bare : Transport := ⟨0, 0, List.ofFn fun i : Fin 6 => (g i).val, #[], false⟩
  { bare with edges := bare.computedEdges }

private theorem poseOf_edge_lt (g : SixPermutations) {a b : Fin 6} (lt : a < b) :
    (poseOf g).edges[edgeBitIndex a b]? = some (edgeBitIndex (g a) (g b)) := by
  simp only [poseOf, Transport.computedEdges, List.getElem?_toArray, List.getElem?_map,
    edgeVertices_ordered lt, Option.map_some,
    List.getElem?_ofFn, a.isLt, b.isLt, dif_pos, Option.getD_some]
  rfl

theorem poseOf_edge (g : SixPermutations) {a b : Fin 6} (hne : a ≠ b) :
    (poseOf g).edges[edgeBitIndex a b]? = some (edgeBitIndex (g a) (g b)) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact poseOf_edge_lt g h
  · rw [edgeBitIndex_symm a b, edgeBitIndex_symm (g a) (g b)]
    exact poseOf_edge_lt g h

theorem poseOf_length (g : SixPermutations) : (poseOf g).edges.toList.length = 15 := by
  simp only [poseOf, Transport.computedEdges, List.toList_toArray, List.length_map]
  decide

def allPoses : List Transport := allPermutations.map poseOf

def rootedHostPolynomial (families : List Family) (mask : Nat) : SparsePolynomial :=
  orientedRootedPolynomial families allPoses mask

/-- Normalize each pose separately, then combine adjacent pairs. This keeps
the intermediate coefficient list short throughout exact checking. -/
def rootedHostPolynomialCompact (families : List Family) (mask : Nat) : SparsePolynomial :=
  compactSum 10 (allPoses.map fun pose => normalizedPolynomial
    (relabelPolynomial pose (rootedPolynomial families (Cost.extractMask mask pose.edges.toList))))

theorem rootedHostPolynomialCompact_value (families : List Family) (mask : Nat) (weight : Nat → Real) :
    polynomialValue weight (rootedHostPolynomialCompact families mask) =
      polynomialValue weight (rootedHostPolynomial families mask) := by
  rw [rootedHostPolynomialCompact, compactSum_value, rootedHostPolynomial, orientedRootedPolynomial_value]
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro pose _
  exact (polynomialValue_normalized _ _).trans (relabelPolynomial_value _ _ _)

private theorem value_rootedHostPolynomial (families : List Family) (mask : Nat) (weight : Nat → Real) :
    polynomialValue weight (rootedHostPolynomial families mask) =
      ∑ g : SixPermutations, polynomialValue weight (relabelPolynomial (poseOf g)
        (rootedPolynomial families (Cost.extractMask mask (poseOf g).edges.toList))) := by
  classical
  rw [rootedHostPolynomial, orientedRootedPolynomial_value, allPoses, List.map_map, ← allPermutations_toFinset]
  rw [Finset.sum_list_map_count]
  apply Finset.sum_congr rfl
  intro g hg
  simp only [List.count_eq_one_of_mem allPermutations_nodup (List.mem_toFinset.mp hg),
    one_nsmul, Function.comp_apply, relabelPolynomial_value]

section Samples

variable {Ω : Type*} [MeasurableSpace Ω] {K : DecoratedSampler Ω}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem rootedHostPolynomial_integral {q : Real}
    (feasible : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (families : List Family) (localFactor : ∀ f ∈ families, f.factor.usesRootOnly f.scheme.size)
    (mask : Nat) :
    scoreIntegral K μ (graphOfMask mask)
      (fun u => polynomialValue (coordinateWeight K u) (rootedHostPolynomial families mask)) =
      ∑ g : SixPermutations, scoreIntegral K μ (graphOfMask mask)
        (fun u => rootedTest K families (permuteDraw g u)) := by
  classical
  let D := (Measure.pi fun _ : Slot => μ)
  let lhs (g : SixPermutations) (u : Slot → Ω) := onHostScore K (graphOfMask mask)
    (fun v => polynomialValue (coordinateWeight K v) (relabelPolynomial (poseOf g)
      (rootedPolynomial families (Cost.extractMask mask (poseOf g).edges.toList)))) u
  let rhs (g : SixPermutations) (u : Slot → Ω) := onHostScore K (graphOfMask mask)
    (fun v => rootedTest K families (permuteDraw g v)) u
  have hs (g : SixPermutations) : lhs g =ᵐ[D] rhs g :=
    relabelledRootedOnHost_ofEdges feasible families localFactor
      (poseOf g) g (poseOf_edge g) (poseOf_length g) mask
  have integrable (g : SixPermutations) : Integrable (rhs g) D :=
    (onHostPolynomial_integrable K μ _ _).congr (hs g)
  change (∫ u, _ ∂D) = ∑ g : SixPermutations, ∫ u, rhs g u ∂D
  rw [← integral_finsetSum _ (fun g _ => integrable g)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr hs] with u hu
  simp_rw [← hu]
  by_cases same : sampledHost K u = graphOfMask mask
  · simpa only [lhs, onHostScore, if_pos same] using
      value_rootedHostPolynomial families mask (coordinateWeight K u)
  · simp only [lhs, onHostScore, if_neg same, Finset.sum_const_zero]

end Samples

end Jacobson.Certificate.Flags

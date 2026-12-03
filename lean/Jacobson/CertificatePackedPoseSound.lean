import Jacobson.CertificatePackedPoseKernel
import Jacobson.CertificatePackedPolynomial

namespace Jacobson.Certificate.PackedPolynomial

open RootNumerics

theorem relabeledSlot_eq (edges : Array Nat) (m : List Nat) :
    relabeledSlot edges m = slot (sortEdges (m.map fun e => edges[e]?.getD 0)) := by
  rcases m with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
  · rfl
  · rfl
  · by_cases h : edges[a]?.getD 0 ≤ edges[b]?.getD 0 <;>
      simp [relabeledSlot, sortEdges, insertEdge, slot, h]
  · rfl

theorem encodeRelabeledTerms_eq (bits : Nat) (edges : Array Nat) (p : Polynomial) :
    encodeRelabeledTerms bits edges p = encodeTerms bits (relabel edges p) := by
  simp [encodeRelabeledTerms, encodeTerms, relabel, List.map_map, Function.comp_def,
    relabeledSlot_eq]

private theorem encodeTerms_append (bits : Nat) (p q : Polynomial) :
    encodeTerms bits (p ++ q) = encodeTerms bits p + encodeTerms bits q := by
  simp [encodeTerms, List.sum_append]

theorem encodePoseChunk_eq (bits mask : Nat) (atMask : Nat → Polynomial)
    (poses : List (Array Nat)) : encodePoseChunk bits mask atMask poses =
      encodeTerms bits (poses.flatMap fun edges =>
        relabel edges (atMask (extract mask edges.toList))) := by
  induction poses with
  | nil => rfl
  | cons edges poses ih =>
    change encodeRelabeledTerms bits edges _ + encodePoseChunk bits mask atMask poses = _
    rw [List.flatMap_cons, encodeTerms_append, encodeRelabeledTerms_eq, ih]

theorem matchesPackedPoses_eq (bits mask : Nat) (limit : Int) (atMask : Nat → Polynomial)
    (poses : List (Array Nat)) (expected : Polynomial) :
    matchesPackedPoses bits mask limit atMask poses expected =
      matchesPackedBounded bits limit expected (poses.flatMap fun edges =>
        relabel edges (atMask (extract mask edges.toList))) := by
  simp only [matchesPackedPoses, matchesPackedBounded, encodePoseChunk_eq]

theorem weightedAttachmentParts_value (weight : Nat → ℝ) (parts0 parts2 parts4 : List Polynomial) :
    polynomialValue weight (weightedAttachmentParts parts0 parts2 parts4) =
      (72 * polynomialValue weight parts0.flatten + 8 * polynomialValue weight parts2.flatten) +
      2 * polynomialValue weight parts4.flatten := by
  change polynomialValue weight (scalePolynomial 72 parts0.flatten ++
    scalePolynomial 8 parts2.flatten ++ scalePolynomial 2 parts4.flatten) = _
  simp only [polynomialValue_append, polynomialValue_scale, Int.cast_ofNat]

#print axioms matchesPackedPoses_eq

end Jacobson.Certificate.PackedPolynomial

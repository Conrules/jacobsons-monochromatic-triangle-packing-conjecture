import Jacobson.CertificatePackedKernel

namespace Jacobson.Certificate.PackedPolynomial

open RootNumerics

/-- Compute the packed lane of a relabeled term without building its monomial. -/
def relabeledSlot (edges : Array Nat) : List Nat → Nat
  | [] => 0
  | [a] => 1 + (edges[a]?.getD 0)
  | [a, b] =>
      let i := edges[a]?.getD 0
      let j := edges[b]?.getD 0
      if i ≤ j then 16 + 15 * i + j else 16 + 15 * j + i
  | m => slot (sortEdges (m.map fun e => edges[e]?.getD 0))

def encodeRelabeledTerms (bits : Nat) (edges : Array Nat) (p : Polynomial) : Int :=
  (p.map fun t => Int.shiftLeft t.2 (bits * relabeledSlot edges t.1)).sum

/-- Sum one packed subtotal per pose, keeping relabeled terms out of the input. -/
def encodePoseChunk (bits mask : Nat) (atMask : Nat → Polynomial)
    (poses : List (Array Nat)) : Int :=
  (poses.map fun edges =>
    encodeRelabeledTerms bits edges (atMask (extract mask edges.toList))).sum

def matchesPackedPoses (bits mask : Nat) (limit : Int) (atMask : Nat → Polynomial)
    (poses : List (Array Nat)) (expected : Polynomial) : Bool :=
  legal expected && decide (coefficientNorm expected + limit < (2 : Int)^bits) &&
    (encodeTerms bits expected == encodePoseChunk bits mask atMask poses)

def weightedAttachmentParts (parts0 parts2 parts4 : List Polynomial) : Polynomial :=
  let scale (multiplicity : Int) (parts : List Polynomial) : Polynomial :=
    parts.flatten.map fun (m, c) => (m, multiplicity * c)
  scale 72 parts0 ++ scale 8 parts2 ++ scale 2 parts4

end Jacobson.Certificate.PackedPolynomial

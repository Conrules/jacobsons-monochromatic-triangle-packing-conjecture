import Jacobson.CertificateDirectCosetKernel

namespace Jacobson.Certificate.RootNumerics.DirectCoset
open PackedPolynomial AttachmentPoses

private theorem chunk_append (bits m : Nat) (atMask : Nat → Polynomial) (a b : List (Array Nat)) :
    encodePoseChunk bits m atMask (a ++ b) =
      encodePoseChunk bits m atMask a + encodePoseChunk bits m atMask b := by
  simp only [encodePoseChunk,List.map_append,List.sum_append]

theorem chunk_flatten (bits m : Nat) (atMask : Nat → Polynomial) (parts : List (List (Array Nat))) :
    encodePoseChunk bits m atMask parts.flatten = (parts.map (encodePoseChunk bits m atMask)).sum := by
  induction parts with
  | nil => rfl
  | cons x xs ih => rw [List.flatten_cons,chunk_append,ih,List.map_cons,List.sum_cons]

theorem check_chunks (bits : Nat) (t0 t2 t4 : List StateTable) (limit : Int) (m : Nat) (row : Polynomial) :
    check bits t0 t2 t4 limit m row =
      (legal row && decide (coefficientNorm row + cap t0 t2 t4 limit < (2:Int)^bits) &&
       (encodeTerms bits row ==
        72 * (partition0.map (encodePoseChunk bits m (tableOriented t0))).sum +
        8 * (partition2.map (encodePoseChunk bits m (tableOriented t2))).sum +
        2 * (partition4.map (encodePoseChunk bits m (tableOriented t4))).sum)) := by
  simp only [check,representatives0,representatives2,representatives4,chunk_flatten]

end Jacobson.Certificate.RootNumerics.DirectCoset

import Jacobson.CertificateDirectCosetKernel
import Jacobson.CertificateRootedAttachmentHostSound

namespace Jacobson.Certificate.RootNumerics.DirectCoset
open Flags PoseCompression AttachmentPoses PackedPolynomial

private def copies : Nat → Polynomial → Polynomial
  | 0, _ => []
  | k+1, p => p ++ copies k p

private theorem copies_bound {p : Polynomial} {limit : Int} (b : Bounded p limit) (k : Nat) :
    Bounded (copies k p) (k*limit) := by
  induction k with
  | zero => exact bounded_nil _ (by simp)
  | succ k ih =>
    simpa only [copies, Nat.cast_succ, add_mul, one_mul, add_comm] using bounded_append b ih

private theorem encode_append (bits : Nat) (p q : Polynomial) :
    encodeTerms bits (p ++ q) = encodeTerms bits p + encodeTerms bits q := by
  simp [encodeTerms, List.sum_append]

private theorem encode_copies (bits k : Nat) (p : Polynomial) :
    encodeTerms bits (copies k p) = k * encodeTerms bits p := by
  induction k with
  | zero => simp [copies, encodeTerms]
  | succ k ih => rw [copies, encode_append, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

private theorem value_copies (k : Nat) (p : Polynomial) (w : Nat → ℝ) :
    polynomialValue w (copies k p) = k * polynomialValue w p := by
  induction k with
  | zero => simp [copies, polynomialValue]
  | succ k ih => rw [copies, polynomialValue_append, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

def compressedValue (t0 t2 t4 : List StateTable) (mask : Nat) (w : Nat → ℝ) : ℝ :=
  72 * (representatives0.map fun e => polynomialValue w (tableAtPose t0 mask e)).sum +
  8 * (representatives2.map fun e => polynomialValue w (tableAtPose t2 mask e)).sum +
  2 * (representatives4.map fun e => polynomialValue w (tableAtPose t4 mask e)).sum

/-- With the three finite table norms checked, the direct integer identity already
gives the evaluation of each row against all weighted coset representatives. -/
theorem value (bits : Nat) (t0 t2 t4 : List StateTable) (limit : Int) (hlim : 0 ≤ limit)
    (bounds : tablesBounded (t0 ++ t2 ++ t4) limit = true)
    (mask : Nat) (row : Polynomial) (checked : check bits t0 t2 t4 limit mask row = true) (w : Nat → ℝ) :
    polynomialValue w row = compressedValue t0 t2 t4 mask w := by
  have each : tablesBounded t0 limit = true ∧ tablesBounded t2 limit = true ∧ tablesBounded t4 limit = true := by
    simpa only [tablesBounded, List.all_append, Bool.and_eq_true_iff, and_assoc] using bounds
  let p0 := representatives0.flatMap (tableAtPose t0 mask)
  let p2 := representatives2.flatMap (tableAtPose t2 mask)
  let p4 := representatives4.flatMap (tableAtPose t4 mask)
  let witness := (copies 72 p0 ++ copies 8 p2) ++ copies 2 p4
  have b0 := poseChunk_bound t0 limit hlim each.1 mask representatives0 (by decide +kernel)
  have b2 := poseChunk_bound t2 limit hlim each.2.1 mask representatives2 (by decide +kernel)
  have b4 := poseChunk_bound t4 limit hlim each.2.2 mask representatives4 (by decide +kernel)
  have bounded : Bounded witness (cap t0 t2 t4 limit) :=
    bounded_append (bounded_append (copies_bound b0 72) (copies_bound b2 8)) (copies_bound b4 2)
  have pose (t : List StateTable) :
      (fun edges => relabel edges (tableOriented t (extract mask edges.toList))) = tableAtPose t mask := rfl
  have same : matchesPackedBounded bits (cap t0 t2 t4 limit) row witness = true := by
    simpa only [matchesPackedBounded, witness, encode_append, encode_copies, p0,p2,p4,
      check, encodePoseChunk_eq, pose, Nat.cast_ofNat] using checked
  rw [sound_bounded bits _ _ _ w bounded.1 bounded.2 same]
  simp only [witness, polynomialValue_append, value_copies, Nat.cast_ofNat, p0,p2,p4,
    polynomialValue_flatMap, compressedValue]

theorem full (t0 t2 t4 : List StateTable) (limit : Int) (hlim : 0 ≤ limit)
    (bounds : tablesBounded (t0 ++ t2 ++ t4) limit = true)
    (inv0 : ∀ h ∈ subgroup0, Symmetric t0 h) (inv2 : ∀ h ∈ subgroup2, Symmetric t2 h)
    (inv4 : ∀ h ∈ subgroup4, Symmetric t4 h) (mask : Nat) (w : Nat → ℝ) :
    compressedValue t0 t2 t4 mask w =
      polynomialValue w (Flags.poseEdges.flatMap (tableAtPose (t0 ++ t2 ++ t4) mask)) := by
  have each : tablesBounded t0 limit = true ∧ tablesBounded t2 limit = true ∧ tablesBounded t4 limit = true := by
    simpa only [tablesBounded, List.all_append, Bool.and_eq_true_iff, and_assoc] using bounds
  have h0 := pose_sum_eq t0 representatives0 subgroup0 covered0 representatives0_valid subgroup0_valid inv0
    (supportedTables_of_bounded t0 limit hlim each.1) mask w
  have h2 := pose_sum_eq t2 representatives2 subgroup2 covered2 representatives2_valid subgroup2_valid inv2
    (supportedTables_of_bounded t2 limit hlim each.2.1) mask w
  have h4 := pose_sum_eq t4 representatives4 subgroup4 covered4 representatives4_valid subgroup4_valid inv4
    (supportedTables_of_bounded t4 limit hlim each.2.2) mask w
  rw [pose_sum_append_value,pose_sum_append_value,h0,h2,h4]
  simp only [compressedValue,subgroup0_length,subgroup2_length,subgroup4_length,Nat.cast_ofNat,add_assoc]

#print axioms value
#print axioms full
end Jacobson.Certificate.RootNumerics.DirectCoset

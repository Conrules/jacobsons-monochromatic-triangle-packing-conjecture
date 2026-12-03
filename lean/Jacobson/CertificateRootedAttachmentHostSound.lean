import Jacobson.CertificateRootedAttachmentCoverage
import Jacobson.CertificatePackedPoseSound
import Jacobson.CertificateRootedSourceValues

namespace Jacobson.Certificate.RootNumerics.AttachmentPoses

open PoseCompression

def PackedParts (tables : List StateTable) (bits mask : Nat) (limit : Int)
    (partition : List (List (Array Nat))) (parts : List Polynomial) : Prop :=
  List.Forall₂ (fun poses polynomial => PackedPolynomial.matchesPackedPoses bits mask
    (poses.length * (tables.length * limit)) (tableOriented tables) poses polynomial = true)
    partition parts

theorem packedParts_value (tables : List StateTable) (bits mask : Nat) (limit : Int)
    (nonnegative : 0 ≤ limit) (bounds : tablesBounded tables limit = true)
    (partition : List (List (Array Nat))) (parts : List Polynomial)
    (poses_good : ∀ poses ∈ partition, poses.all goodPose = true)
    (checked : PackedParts tables bits mask limit partition parts) (weight : Nat → ℝ) :
    polynomialValue weight parts.flatten =
      (partition.flatten.map fun p => polynomialValue weight (tableAtPose tables mask p)).sum := by
  have translated : List.Forall₂ (fun poses polynomial =>
      PackedPolynomial.matchesPackedBounded bits (poses.length * (tables.length * limit))
        polynomial (poses.flatMap (tableAtPose tables mask)) = true) partition parts := by
    clear poses_good
    unfold PackedParts at checked
    induction checked with
    | nil => exact .nil
    | @cons poses polynomial _ _ h _ ih =>
      refine .cons ?_ ih
      rw [PackedPolynomial.matchesPackedPoses_eq] at h
      exact h
  simpa only [polynomialValue_flatMap] using packedPartsBounded_value
    tables bits mask limit nonnegative bounds partition parts poses_good translated weight

theorem weightedAttachment_check_value (tables0 tables2 tables4 : List StateTable)
    (bits sumBits mask : Nat) (limit : Int) (nonnegative : 0 ≤ limit)
    (bounds : tablesBounded (tables0 ++ tables2 ++ tables4) limit = true)
    (invariant0 : ∀ h ∈ subgroup0, Symmetric tables0 h)
    (invariant2 : ∀ h ∈ subgroup2, Symmetric tables2 h)
    (invariant4 : ∀ h ∈ subgroup4, Symmetric tables4 h)
    (parts0 parts2 parts4 : List Polynomial) (expected : Polynomial)
    (check0 : PackedParts tables0 bits mask limit partition0 parts0)
    (check2 : PackedParts tables2 bits mask limit partition2 parts2)
    (check4 : PackedParts tables4 bits mask limit partition4 parts4)
    (sum_checked : PackedPolynomial.matchesPacked sumBits expected
      (PackedPolynomial.weightedAttachmentParts parts0 parts2 parts4) = true)
    (weight : Nat → ℝ) :
    polynomialValue weight expected =
      polynomialValue weight (Flags.poseEdges.flatMap (tableAtPose (tables0 ++ tables2 ++ tables4) mask)) := by
  have each : tablesBounded tables0 limit = true ∧
      tablesBounded tables2 limit = true ∧ tablesBounded tables4 limit = true := by
    simpa only [tablesBounded, List.all_append, Bool.and_eq_true_iff, and_assoc] using bounds
  have value0 := packedParts_value tables0 bits mask limit nonnegative each.1
    partition0 parts0 partition0_good check0 weight
  have value2 := packedParts_value tables2 bits mask limit nonnegative each.2.1
    partition2 parts2 partition2_good check2 weight
  have value4 := packedParts_value tables4 bits mask limit nonnegative each.2.2
    partition4 parts4 partition4_good check4 weight
  have orbit0 := pose_sum_eq tables0 representatives0 subgroup0 covered0 representatives0_valid
    subgroup0_valid invariant0 (supportedTables_of_bounded tables0 limit nonnegative each.1) mask weight
  have orbit2 := pose_sum_eq tables2 representatives2 subgroup2 covered2 representatives2_valid
    subgroup2_valid invariant2 (supportedTables_of_bounded tables2 limit nonnegative each.2.1) mask weight
  have orbit4 := pose_sum_eq tables4 representatives4 subgroup4 covered4 representatives4_valid
    subgroup4_valid invariant4 (supportedTables_of_bounded tables4 limit nonnegative each.2.2) mask weight
  rw [subgroup0_length, representatives0] at orbit0
  rw [subgroup2_length, representatives2] at orbit2
  rw [subgroup4_length, representatives4] at orbit4
  rw [PackedPolynomial.sound sumBits _ _ weight sum_checked,
    PackedPolynomial.weightedAttachmentParts_value, pose_sum_append_value, pose_sum_append_value,
    orbit0, orbit2, orbit4, value0, value2, value4] <;> norm_num [add_assoc]

#print axioms weightedAttachment_check_value

end Jacobson.Certificate.RootNumerics.AttachmentPoses

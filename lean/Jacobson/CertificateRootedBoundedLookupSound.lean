import Jacobson.CertificateRootedSourceValues

namespace Jacobson.Certificate.RootNumerics

open Flags Local Orbits

/-- Bounded numerical chunks can use a verified Gram lookup on the legal
matrix indices, as found in the original finite flag families. -/
theorem rooted_bounded_partition_check_sound_with_lookups (lookups : List FamilyLookup)
    (data : List Family) (groups : List Group) (tables : List StateTable) (entry : Entry)
    (data_eq : data = lookups.map (fun f => f.family.numerics))
    (entry_eq : ∀ g f, lookups[g]? = some f →
      ∀ i j : Fin f.family.dimension, entry g i.val j.val = f.entry i j)
    (coverage : (groups.flatMap Group.families).Perm data.zipIdx)
    (checked : List.Forall₂ (fun g t => g.Shape ∧ t.Correct g entry) groups tables)
    (partition : List (List (Array Nat))) (partition_eq : partition.flatten = poseEdges)
    (limit : Int) (nonneg : 0 ≤ limit) (bound : tablesBounded tables limit = true)
    (valid : ∀ poses ∈ partition, poses.all goodPose = true)
    (bits mask : Nat) (parts : List Polynomial) (expected : Polynomial)
    (hParts : List.Forall₂ (fun poses p => PackedPolynomial.matchesPackedBounded bits
      (poses.length * (tables.length * limit)) p
      (poses.flatMap (tableAtPose tables mask)) = true) partition parts)
    (hSum : PackedPolynomial.matchesPacked bits expected parts.flatten = true)
    (weight : Nat → Real) :
    polynomialValue weight expected =
      polynomialValue weight (rootedHostPolynomial (lookups.map FamilyLookup.family) mask) := by
  have eq_pose (p : Array Nat) :
      polynomialValue weight (tableAtPose tables mask p) =
        polynomialValue weight (rootedWithEdges lookups mask p) := by
    rw [tableAtPose_value data groups tables entry coverage checked,
      numerics_atPose_eq lookups data entry data_eq entry_eq]
  rw [PackedPolynomial.sound bits _ _ weight hSum,
    packedPartsBounded_value tables bits mask limit nonneg bound _ _ valid hParts,
    partition_eq, polynomialValue_flatMap]
  simp only [eq_pose]
  exact rootedWithEdges_value lookups mask weight

theorem CheckedRootRows.append {families : List Flags.Family} {left right : List RawHost}
    (hLeft : CheckedRootRows families left) (hRight : CheckedRootRows families right) :
    CheckedRootRows families (left ++ right) := by
  induction hLeft with
  | nil => exact hRight
  | cons head tail ih => exact .cons head ih

end Jacobson.Certificate.RootNumerics


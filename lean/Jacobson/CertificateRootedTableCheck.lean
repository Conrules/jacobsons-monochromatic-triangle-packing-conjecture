
import Jacobson.CertificateRootedStateSemantics
import Jacobson.CertificatePackedPolynomial

/-! Verify the integer identity on bounded blocks of relabelings, using
only the checked state-table values in the numerical comparison. -/
namespace Jacobson.Certificate.RootNumerics

open Flags

def checkedTableChunks (tables : List StateTable) (bits mask : Nat) :
    List (Array Nat) → List RootedChunk → Bool
  | edges, [] => edges.isEmpty
  | edges, chunk::rest =>
    PackedPolynomial.matchesPacked bits chunk.polynomial
      ((edges.take chunk.count).flatMap (tableAtPose tables mask)) &&
      checkedTableChunks tables bits mask (edges.drop chunk.count) rest

theorem checkedTableChunks_value (tables : List StateTable) (bits mask : Nat)
    (edges : List (Array Nat)) (chunks : List RootedChunk)
    (h : checkedTableChunks tables bits mask edges chunks = true) (weight : Nat → Real) :
    polynomialValue weight (chunks.flatMap RootedChunk.polynomial) =
      (edges.map fun p => polynomialValue weight (tableAtPose tables mask p)).sum := by
  induction chunks generalizing edges with
  | nil =>
    have hempty : edges = [] := List.isEmpty_iff.mp h
    simp [hempty]
  | cons chunk rest ih =>
    have ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
    simp only [List.flatMap_cons,polynomialValue_append]
    have hhead := PackedPolynomial.sound bits chunk.polynomial
      ((edges.take chunk.count).flatMap (tableAtPose tables mask)) weight head
    rw [hhead,ih _ tail,polynomialValue_flatMap,
      ← List.sum_append,← List.map_append,List.take_append_drop]

theorem rooted_table_check_sound (lookups : List FamilyLookup) (data : List Family)
    (groups : List Group) (tables : List StateTable) (entry : Entry)
    (data_eq : data = lookups.map (fun f => f.family.numerics))
    (entry_eq : ∀ g f, lookups[g]? = some f →
      ∀ i j : Fin f.family.dimension, entry g i.val j.val = f.entry i j)
    (coverage : (groups.flatMap Group.families).Perm data.zipIdx)
    (checked : List.Forall₂ (fun g t => g.Shape ∧ t.Correct g entry) groups tables)
    (edges : List (Array Nat)) (edges_eq : edges = poseEdges)
    (bits mask : Nat) (chunks : List RootedChunk) (expected : Polynomial)
    (hChunks : checkedTableChunks tables bits mask edges chunks = true)
    (hSum : PackedPolynomial.matchesPacked bits expected
      (chunks.flatMap RootedChunk.polynomial) = true) (weight : Nat → Real) :
    polynomialValue weight expected =
      polynomialValue weight (rootedHostPolynomial (lookups.map FamilyLookup.family) mask) := by
  have eq_pose (p : Array Nat) :
      polynomialValue weight (tableAtPose tables mask p) =
        polynomialValue weight (rootedWithEdges lookups mask p) := by
    rw [tableAtPose_value data groups tables entry coverage checked,
      numerics_atPose_eq lookups data entry data_eq entry_eq]
  rw [PackedPolynomial.sound bits _ _ weight hSum,
    checkedTableChunks_value tables bits mask edges chunks hChunks,
    edges_eq]
  simp only [eq_pose]
  exact rootedWithEdges_value lookups mask weight


/-- Checked blocks of a shared partition can be assembled without
re-evaluating any of their coefficient comparisons. -/
theorem packedParts_value (tables : List StateTable) (bits mask : Nat)
    (partition : List (List (Array Nat))) (parts : List Polynomial)
    (hParts : List.Forall₂ (fun poses p => PackedPolynomial.matchesPacked bits p
      (poses.flatMap (tableAtPose tables mask)) = true) partition parts)
    (weight : Nat → Real) :
    polynomialValue weight parts.flatten =
      polynomialValue weight (partition.flatten.flatMap (tableAtPose tables mask)) := by
  induction hParts with
  | nil => rfl
  | @cons poses p rest next head tail ih =>
    simp only [List.flatten_cons,List.flatMap_append,polynomialValue_append,ih]
    rw [PackedPolynomial.sound bits p _ weight head]

theorem rooted_partition_check_sound (lookups : List FamilyLookup) (data : List Family)
    (groups : List Group) (tables : List StateTable) (entry : Entry)
    (data_eq : data = lookups.map (fun f => f.family.numerics))
    (entry_eq : ∀ g f, lookups[g]? = some f →
      ∀ i j : Fin f.family.dimension, entry g i.val j.val = f.entry i j)
    (coverage : (groups.flatMap Group.families).Perm data.zipIdx)
    (checked : List.Forall₂ (fun g t => g.Shape ∧ t.Correct g entry) groups tables)
    (partition : List (List (Array Nat))) (partition_eq : partition.flatten = poseEdges)
    (bits mask : Nat) (parts : List Polynomial) (expected : Polynomial)
    (hParts : List.Forall₂ (fun poses p => PackedPolynomial.matchesPacked bits p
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
    packedParts_value tables bits mask partition parts hParts,partition_eq,
    polynomialValue_flatMap]
  simp only [eq_pose]
  exact rootedWithEdges_value lookups mask weight

end Jacobson.Certificate.RootNumerics

import Jacobson.CertificateRootedTableCheck
import Jacobson.CertificateRootedBounds
import Jacobson.CertificateOrbits
import Jacobson.CertificateLocal

/-! Connect verified numerical coefficient checks to the original ordered
list of rooted flag families and to the exact local source rows. -/
namespace Jacobson.Certificate.RootNumerics

open Flags Local Orbits

theorem direct_entry_match (source : List Flags.Family) (entry : Entry)
    (h : ∀ g (valid : g < source.length) i j, i < (source[g]'valid).dimension →
      (source[g]'valid).values[(source[g]'valid).dimension * j+i]?.getD 0 = entry g i j) :
    ∀ g f, (source.map FamilyLookup.direct)[g]? = some f →
      ∀ i j : Fin f.family.dimension, entry g i.val j.val = f.entry i j := by
  intro g f hf i j
  have hg : g < source.length := by
    by_contra hn
    simp [List.getElem?_map, List.getElem?_eq_none (by omega : source.length ≤ g)] at hf
  have he : FamilyLookup.direct (source[g]'hg) = f := by
    simpa only [List.getElem?_map, List.getElem?_eq_getElem hg, Option.map_some,
      Option.some.injEq] using hf
  subst f
  exact (h g hg i.val j.val i.isLt).symm

theorem rooted_partition_check_sound_of_source (source : List Flags.Family)
    (data : List RootNumerics.Family) (groups : List Group) (tables : List StateTable) (entry : Entry)
    (data_eq : data = source.map Flags.Family.numerics)
    (entry_eq : ∀ g (valid : g < source.length) i j, i < (source[g]'valid).dimension →
      (source[g]'valid).values[(source[g]'valid).dimension * j+i]?.getD 0 = entry g i j)
    (coverage : (groups.flatMap Group.families).Perm data.zipIdx)
    (checked : List.Forall₂ (fun g t => g.Shape ∧ t.Correct g entry) groups tables)
    (partition : List (List (Array Nat))) (partition_eq : partition.flatten = poseEdges)
    (bits mask : Nat) (parts : List Polynomial) (expected : Polynomial)
    (hParts : List.Forall₂ (fun poses p => PackedPolynomial.matchesPacked bits p
      (poses.flatMap (tableAtPose tables mask)) = true) partition parts)
    (hSum : PackedPolynomial.matchesPacked bits expected parts.flatten = true)
    (weight : Nat → Real) :
    polynomialValue weight expected =
      polynomialValue weight (rootedHostPolynomial source mask) := by
  have hmap : (source.map FamilyLookup.direct).map FamilyLookup.family = source := by
    simp [List.map_map,Function.comp_def,FamilyLookup.direct]
  have hdata : data = (source.map FamilyLookup.direct).map (fun f => f.family.numerics) := by
    simpa only [List.map_map,Function.comp_def,FamilyLookup.direct] using data_eq
  simpa only [hmap] using rooted_partition_check_sound (source.map FamilyLookup.direct)
    data groups tables entry hdata (direct_entry_match source entry entry_eq) coverage checked
    partition partition_eq bits mask parts expected hParts hSum weight

theorem packedPartsBounded_value (tables : List StateTable) (bits mask : Nat)
    (limit : Int) (nonneg : 0 ≤ limit) (bound : tablesBounded tables limit = true)
    (partition : List (List (Array Nat))) (parts : List Polynomial)
    (valid : ∀ poses ∈ partition, poses.all goodPose = true)
    (hParts : List.Forall₂ (fun poses p => PackedPolynomial.matchesPackedBounded bits
      (poses.length * (tables.length * limit)) p
      (poses.flatMap (tableAtPose tables mask)) = true) partition parts)
    (weight : Nat → Real) :
    polynomialValue weight parts.flatten =
      polynomialValue weight (partition.flatten.flatMap (tableAtPose tables mask)) := by
  induction hParts with
  | nil => rfl
  | @cons poses p rest next head tail ih =>
    have h := poseChunk_bound tables limit nonneg bound mask poses (valid poses List.mem_cons_self)
    simp only [List.flatten_cons,List.flatMap_append,polynomialValue_append]
    rw [PackedPolynomial.sound_bounded bits _ p _ weight h.1 h.2 head,
      ih (fun block hm => valid block (List.mem_cons_of_mem _ hm))]

theorem rooted_bounded_partition_check_sound_of_source (source : List Flags.Family)
    (data : List RootNumerics.Family) (groups : List Group) (tables : List StateTable) (entry : Entry)
    (data_eq : data = source.map Flags.Family.numerics)
    (entry_eq : ∀ g (valid : g < source.length) i j, i < (source[g]'valid).dimension →
      (source[g]'valid).values[(source[g]'valid).dimension * j+i]?.getD 0 = entry g i j)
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
      polynomialValue weight (rootedHostPolynomial source mask) := by
  let lookups := source.map FamilyLookup.direct
  have hmap : lookups.map FamilyLookup.family = source := by
    simp [lookups,List.map_map,Function.comp_def,FamilyLookup.direct]
  have hdata : data = lookups.map (fun f => f.family.numerics) := by
    simpa only [lookups,List.map_map,Function.comp_def,FamilyLookup.direct] using data_eq
  have eq_pose (p : Array Nat) :
      polynomialValue weight (tableAtPose tables mask p) =
        polynomialValue weight (rootedWithEdges lookups mask p) := by
    rw [tableAtPose_value data groups tables entry coverage checked,
      numerics_atPose_eq lookups data entry hdata (direct_entry_match source entry entry_eq)]
  rw [PackedPolynomial.sound bits _ _ weight hSum,
    packedPartsBounded_value tables bits mask limit nonneg bound _ _ valid hParts,
    partition_eq,polynomialValue_flatMap,← hmap]
  simp only [eq_pose]
  exact rootedWithEdges_value lookups mask weight

/-- Each row has the same value as its reconstructed rooted polynomial. -/
inductive CheckedRootRows (families : List Flags.Family) : List RawHost → Prop
  | nil : CheckedRootRows families []
  | cons {host : RawHost} {rest : List RawHost}
    (proof : ∀ weight, polynomialValue weight (rawHostPolynomial host) =
      polynomialValue weight (rootedHostPolynomial families host.mask))
    (tail : CheckedRootRows families rest) : CheckedRootRows families (host::rest)

theorem CheckedRootRows.sound {families : List Flags.Family} {rows : List RawHost}
    (h : CheckedRootRows families rows) (host : RawHost) (mem : host ∈ rows) (weight : Nat → Real) :
    polynomialValue weight (rawHostPolynomial host) =
      polynomialValue weight (rootedHostPolynomial families host.mask) := by
  induction h with
  | nil => simp at mem
  | cons first rest ih =>
    rcases List.mem_cons.mp mem with (rfl | ht)
    · exact first weight
    · exact ih ht

end Jacobson.Certificate.RootNumerics




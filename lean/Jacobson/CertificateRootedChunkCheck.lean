
import Jacobson.CertificateRootedPackedLookup
import Jacobson.CertificateRadixPolynomial

/-! Verify oriented rooted polynomials in bounded blocks of vertex
relabelings. The sum of the checked blocks has the same evaluation as
the full rooted polynomial. -/

namespace Jacobson.Certificate.Flags

open Orbits Local

/-- A pose needs only its edge map for polynomial evaluation. -/
def poseEdges : List (Array Nat) := allPoses.map (·.edges)

def FamilyLookup.direct (family : Family) : FamilyLookup where
  family := family
  entry i j := family.values[family.dimension * j.val + i.val]?.getD 0
  correct _ _ := rfl

def rootedWithEdges (lookups : List FamilyLookup) (mask : Nat) (edges : Array Nat) :
    SparsePolynomial :=
  let pose : Transport := ⟨0,0,[],edges,false⟩
  relabelPolynomial pose (cachedRootedPolynomial lookups (Cost.extractMask mask edges.toList))

def rootedChunkPolynomial (lookups : List FamilyLookup) (mask : Nat) :
    List (Array Nat) → SparsePolynomial :=
  fun edges => radixSum 10 (edges.map fun e => radixPolynomial (rootedWithEdges lookups mask e))

structure RootedChunk where
  count : Nat
  polynomial : SparsePolynomial

def checkRootedChunk (lookups : List FamilyLookup) (mask : Nat)
    (edges : List (Array Nat)) (chunk : RootedChunk) : Bool :=
  matchesRadix chunk.polynomial (rootedChunkPolynomial lookups mask (edges.take chunk.count))

def checkRootedChunks (lookups : List FamilyLookup) (mask : Nat) :
    List (Array Nat) → List RootedChunk → Bool
  | edges, [] => edges.isEmpty
  | edges, chunk::rest =>
    checkRootedChunk lookups mask edges chunk &&
      checkRootedChunks lookups mask (edges.drop chunk.count) rest

theorem checkRootedChunks_values (lookups : List FamilyLookup) (mask : Nat)
    (edges : List (Array Nat)) (chunks : List RootedChunk) (weight : Nat → Real)
    (h : checkRootedChunks lookups mask edges chunks = true) :
    (chunks.map (fun c => polynomialValue weight c.polynomial)).sum =
      (edges.map fun e => polynomialValue weight (rootedWithEdges lookups mask e)).sum := by
  induction chunks generalizing edges with
  | nil =>
    have hempty : edges = [] := List.isEmpty_iff.mp h
    simp [hempty]
  | cons chunk rest ih =>
    have ⟨ht,hd⟩ := Bool.and_eq_true_iff.mp h
    have hFirst := polynomialValue_eq_of_matchesRadix weight ht
    change polynomialValue weight chunk.polynomial =
        polynomialValue weight (rootedChunkPolynomial lookups mask (edges.take chunk.count)) at hFirst
    simp only [rootedChunkPolynomial,radixSum_value,List.map_map,Function.comp_def,
      radixPolynomial_value] at hFirst
    simp only [List.map_cons,List.sum_cons]
    rw [hFirst,ih _ hd,← List.sum_append,← List.map_append,List.take_append_drop]

theorem rootedWithEdges_value (lookups : List FamilyLookup) (mask : Nat)
    (weight : Nat → Real) :
    (poseEdges.map fun e => polynomialValue weight (rootedWithEdges lookups mask e)).sum =
      polynomialValue weight (rootedHostPolynomial (lookups.map FamilyLookup.family) mask) := by
  rw [poseEdges,List.map_map,rootedHostPolynomial,orientedRootedPolynomial_value]
  congr 1
  apply List.map_congr_left
  intro pose _
  simp only [Function.comp_apply,rootedWithEdges,← cachedRootedPolynomial_eq,
    relabelPolynomial_value]

def combineRootedChunks (chunks : List RootedChunk) : SparsePolynomial :=
  radixSum 10 (chunks.map RootedChunk.polynomial)

theorem rootedChunkCheck_sound (lookups : List FamilyLookup) (mask : Nat)
    (chunks : List RootedChunk) (expected : SparsePolynomial)
    (hcheck : checkRootedChunks lookups mask poseEdges chunks = true)
    (hcombine : matchesRadix expected (combineRootedChunks chunks) = true)
    (weight : Nat → Real) :
    polynomialValue weight expected =
      polynomialValue weight (rootedHostPolynomial (lookups.map FamilyLookup.family) mask) := by
  rw [polynomialValue_eq_of_matchesRadix weight hcombine,combineRootedChunks,radixSum_value,
    List.map_map]
  exact (checkRootedChunks_values lookups mask poseEdges chunks weight hcheck).trans
    (rootedWithEdges_value lookups mask weight)

end Jacobson.Certificate.Flags

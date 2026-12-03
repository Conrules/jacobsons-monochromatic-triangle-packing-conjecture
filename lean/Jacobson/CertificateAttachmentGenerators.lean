import Jacobson.CertificateRootedPoseCompression
import Jacobson.CertificateRootedAttachmentPoseData

/-! The six attachment generator poses and exact group coverage by words. -/
namespace Jacobson.Certificate.RootNumerics.AttachmentPoses

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private abbrev GeneratorWord (n : Nat) := Fin n × List (Fin n)

private def evalWord {n : Nat} (generator : Fin n → Array Nat)
    (word : GeneratorWord n) : Array Nat :=
  (word.2.map generator).foldl PoseCompression.compose (generator word.1)

private theorem evalWord_generated {n : Nat} (generator : Fin n → Array Nat)
    (word : GeneratorWord n) : PoseCompression.Generated (List.ofFn generator) (evalWord generator word) := by
  unfold evalWord
  apply PoseCompression.Generated.foldl_compose
  · exact .generator (List.mem_ofFn.mpr ⟨word.1, rfl⟩)
  · intro edges member
    obtain ⟨i, _, relation⟩ := List.mem_map.mp member
    exact List.mem_ofFn.mpr ⟨i, relation⟩

def generator0 : Fin 3 → Array Nat := ![
  #[0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14],
  #[1, 0, 2, 3, 4, 5, 9, 10, 11, 6, 7, 8, 12, 13, 14],
  #[12, 13, 2, 6, 9, 14, 3, 7, 10, 4, 8, 11, 0, 1, 5]
]

def generators0 : List (Array Nat) := List.ofFn generator0

private def words0 : List (GeneratorWord 3) := [
  (0, [0]),
  (2, []),
  (2, [1, 2]),
  (2, [1]),
  (2, [0, 2]),
  (2, [0]),
  (2, [0, 1, 2]),
  (2, [0, 1]),
  (2, [1, 0, 2]),
  (2, [1, 0]),
  (2, [0, 1, 0, 2]),
  (2, [0, 1, 0]),
  (1, []),
  (1, [2]),
  (1, [2, 1, 2]),
  (1, [2, 1]),
  (1, [2, 0, 2]),
  (1, [2, 0]),
  (1, [2, 0, 1, 2]),
  (1, [2, 0, 1]),
  (1, [2, 1, 0, 2]),
  (1, [2, 1, 0]),
  (1, [2, 0, 1, 0, 2]),
  (1, [2, 0, 1, 0]),
  (0, []),
  (0, [2]),
  (0, [2, 1, 2]),
  (0, [2, 1]),
  (0, [2, 0, 2]),
  (0, [2, 0]),
  (0, [2, 0, 1, 2]),
  (0, [2, 0, 1]),
  (0, [2, 1, 0, 2]),
  (0, [2, 1, 0]),
  (0, [2, 0, 1, 0, 2]),
  (0, [2, 0, 1, 0]),
  (0, [1]),
  (0, [1, 2]),
  (0, [1, 2, 1, 2]),
  (0, [1, 2, 1]),
  (0, [1, 2, 0, 2]),
  (0, [1, 2, 0]),
  (0, [1, 2, 0, 1, 2]),
  (0, [1, 2, 0, 1]),
  (0, [1, 2, 1, 0, 2]),
  (0, [1, 2, 1, 0]),
  (0, [1, 2, 0, 1, 0, 2]),
  (0, [1, 2, 0, 1, 0]),
  (1, [0]),
  (1, [0, 2]),
  (1, [0, 2, 1, 2]),
  (1, [0, 2, 1]),
  (1, [0, 2, 0, 2]),
  (1, [0, 2, 0]),
  (1, [0, 2, 0, 1, 2]),
  (1, [0, 2, 0, 1]),
  (1, [0, 2, 1, 0, 2]),
  (1, [0, 2, 1, 0]),
  (1, [0, 2, 0, 1, 0, 2]),
  (1, [0, 2, 0, 1, 0]),
  (0, [1, 0]),
  (0, [1, 0, 2]),
  (0, [1, 0, 2, 1, 2]),
  (0, [1, 0, 2, 1]),
  (0, [1, 0, 2, 0, 2]),
  (0, [1, 0, 2, 0]),
  (0, [1, 0, 2, 0, 1, 2]),
  (0, [1, 0, 2, 0, 1]),
  (0, [1, 0, 2, 1, 0, 2]),
  (0, [1, 0, 2, 1, 0]),
  (0, [1, 0, 2, 0, 1, 0, 2]),
  (0, [1, 0, 2, 0, 1, 0])
]

private theorem words0_exact :
    words0.map (evalWord generator0) = subgroup0 := by decide +kernel

theorem subgroup0_generated {edges : Array Nat} (member : edges ∈ subgroup0) :
    PoseCompression.Generated generators0 edges := by
  rw [← words0_exact] at member
  obtain ⟨word, _, rfl⟩ := List.mem_map.mp member
  exact evalWord_generated generator0 word

def generator2 : Fin 2 → Array Nat := ![
  #[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 12, 13, 10, 11, 14],
  #[0, 3, 4, 1, 2, 7, 8, 5, 6, 14, 10, 12, 11, 13, 9]
]

def generators2 : List (Array Nat) := List.ofFn generator2

private def words2 : List (GeneratorWord 2) := [
  (0, [0]),
  (1, []),
  (1, [0, 1]),
  (1, [0]),
  (0, []),
  (0, [1]),
  (0, [1, 0, 1]),
  (0, [1, 0])
]

private theorem words2_exact :
    words2.map (evalWord generator2) = subgroup2 := by decide +kernel

theorem subgroup2_generated {edges : Array Nat} (member : edges ∈ subgroup2) :
    PoseCompression.Generated generators2 edges := by
  rw [← words2_exact] at member
  obtain ⟨word, _, rfl⟩ := List.mem_map.mp member
  exact evalWord_generated generator2 word

def generator4 : Fin 1 → Array Nat := ![
  #[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 11, 10, 13, 12, 14]
]

def generators4 : List (Array Nat) := List.ofFn generator4

private def words4 : List (GeneratorWord 1) := [
  (0, [0]),
  (0, [])
]

private theorem words4_exact :
    words4.map (evalWord generator4) = subgroup4 := by decide +kernel

theorem subgroup4_generated {edges : Array Nat} (member : edges ∈ subgroup4) :
    PoseCompression.Generated generators4 edges := by
  rw [← words4_exact] at member
  obtain ⟨word, _, rfl⟩ := List.mem_map.mp member
  exact evalWord_generated generator4 word

end Jacobson.Certificate.RootNumerics.AttachmentPoses

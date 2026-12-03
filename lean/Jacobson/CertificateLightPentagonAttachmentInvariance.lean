import Jacobson.CertificateAttachmentGenerators
import Jacobson.CertificateLightPentagonAttachmentChecks.All
import Jacobson.CertificateLightPentagonAttachmentSound

/-! The exact state table symmetries discharge the fixed numerical premise
in the compressed light-pentagon reconstruction. -/
namespace Jacobson.Certificate.LightPentagon.SourceRows

open RootNumerics RootNumerics.PoseCompression RootNumerics.AttachmentPoses AttachmentData

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem generator0_invariant (g : Fin 3) : Symmetric tables0 (generator0 g) := by
  fin_cases g
  · apply symmetric_of_tables
    intro t ht m w
    simp only [tables0, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst t
    exact Attachment.value00_0 m w
  · apply symmetric_of_tables
    intro t ht m w
    simp only [tables0, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst t
    exact Attachment.value00_1 m w
  · apply symmetric_of_tables
    intro t ht m w
    simp only [tables0, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst t
    exact Attachment.value00_2 m w

private theorem generated0_invariant (supported : SupportedTables tables0 15)
    {h : Array Nat} (member : h ∈ subgroup0) : Symmetric tables0 h := by
  have valid : ∀ i : Fin 3, checkValid (generator0 i) = true := by decide +kernel
  have initial : ∀ p ∈ generators0, Valid p ∧ Symmetric tables0 p := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨valid_of_check (valid i), generator0_invariant i⟩
  exact (generated_valid_symmetric tables0 supported initial
    (subgroup0_generated member)).2

private theorem generator2_invariant (g : Fin 2) : Symmetric tables2 (generator2 g) := by
  fin_cases g
  · apply symmetric_of_tables
    intro t ht m w
    simp only [tables2, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact Attachment.value01_0 m w
    · exact Attachment.value02_0 m w
  · apply symmetric_of_tables
    intro t ht m w
    simp only [tables2, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact Attachment.value01_1 m w
    · exact Attachment.value02_1 m w

private theorem generated2_invariant (supported : SupportedTables tables2 15)
    {h : Array Nat} (member : h ∈ subgroup2) : Symmetric tables2 h := by
  have valid : ∀ i : Fin 2, checkValid (generator2 i) = true := by decide +kernel
  have initial : ∀ p ∈ generators2, Valid p ∧ Symmetric tables2 p := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨valid_of_check (valid i), generator2_invariant i⟩
  exact (generated_valid_symmetric tables2 supported initial
    (subgroup2_generated member)).2

private theorem generator4_invariant (g : Fin 1) : Symmetric tables4 (generator4 g) := by
  fin_cases g
  · apply symmetric_of_tables
    intro t ht m w
    simp only [tables4, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Attachment.value03_0 m w
    · exact Attachment.value04_0 m w
    · exact Attachment.value05_0 m w
    · exact Attachment.value06_0 m w
    · exact Attachment.value07_0 m w
    · exact Attachment.value08_0 m w
    · exact Attachment.value09_0 m w
    · exact Attachment.value10_0 m w
    · exact Attachment.value11_0 m w
    · exact Attachment.value12_0 m w
    · exact Attachment.value13_0 m w

private theorem generated4_invariant (supported : SupportedTables tables4 15)
    {h : Array Nat} (member : h ∈ subgroup4) : Symmetric tables4 h := by
  have valid : ∀ i : Fin 1, checkValid (generator4 i) = true := by decide +kernel
  have initial : ∀ p ∈ generators4, Valid p ∧ Symmetric tables4 p := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨valid_of_check (valid i), generator4_invariant i⟩
  exact (generated_valid_symmetric tables4 supported initial
    (subgroup4_generated member)).2

theorem attachment_invariance : AttachmentInvariance := by
  have h := NumericalData.Preview.tables_bounded
  rw [tables_split] at h
  simp only [tablesBounded, List.all_append, Bool.and_eq_true_iff] at h
  obtain ⟨⟨h0, h2⟩, h4⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    exact generated0_invariant (supportedTables_of_bounded tables0 _ (by positivity) h0) hp
  · intro p hp
    exact generated2_invariant (supportedTables_of_bounded tables2 _ (by positivity) h2) hp
  · intro p hp
    exact generated4_invariant (supportedTables_of_bounded tables4 _ (by positivity) h4) hp

#print axioms attachment_invariance

end Jacobson.Certificate.LightPentagon.SourceRows

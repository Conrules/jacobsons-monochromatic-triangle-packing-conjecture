import Jacobson.PentagonBadModel
import Mathlib.Tactic

namespace Jacobson.Pentagon.BadModel
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

variable (P : Fin 5 → Type*) [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
variable (B : Type*) [Fintype B] [DecidableEq B]

theorem point_mem_sampleEdge (x : Sample P) (p : RootPair) (i : Fin 5) (a : P i) :
    Sum.inl (Sigma.mk i a) ∈ (sampleEdge P B x p).val ↔
      x i = a ∧ (p.val.1 = i ∨ p.val.2 = i) := by
  have hm : Sum.inl (Sigma.mk i a) ∈ (sampleEdge P B x p).val ↔
      Sum.inl (Sigma.mk i a) = samplePoint P B x p.val.1 ∨
      Sum.inl (Sigma.mk i a) = samplePoint P B x p.val.2 := by simp [sampleEdge,pairEdge]
  rw [hm]
  constructor
  · rintro (h | h)
    · have hi : i = p.val.1 := congrArg Sigma.fst (Sum.inl.inj h)
      subst i
      have ha : a = x p.val.1 := by simpa [samplePoint] using h
      exact ⟨ha.symm,Or.inl rfl⟩
    · have hi : i = p.val.2 := congrArg Sigma.fst (Sum.inl.inj h)
      subst i
      have ha : a = x p.val.2 := by simpa [samplePoint] using h
      exact ⟨ha.symm,Or.inr rfl⟩
  · rintro ⟨ha,h | h⟩
    · subst i
      exact Or.inl (by simp [samplePoint,ha])
    · subst i
      exact Or.inr (by simp [samplePoint,ha])

theorem bad_good_incident (b b' : B) (i : Fin 5) (a : P i)
    (x : Sample P) (p : RootPair) :
    Incident (badGoodEdge P B b i a) (badTriangle P B b' x p) ↔
      b' = b ∧ x i = a ∧ (p.val.1 = i ∨ p.val.2 = i) := by
  change {Sum.inr b,Sum.inl (Sigma.mk i a)} ⊆
    insert (Sum.inr b') (sampleEdge P B x p).val ↔ _
  rw [insert_subset_iff,singleton_subset_iff]
  simp [bad_not_mem_sampleEdge,point_mem_sampleEdge,eq_comm]

def goodPairEdge (x y : Good P) (h : x ≠ y) : Edge (Vertex P B) :=
  pairEdge (Sum.inl x) (Sum.inl y) (fun hh => h (Sum.inl.inj hh))

theorem good_good_incident (i j : Fin 5) (a : P i) (b : P j)
    (hab : (Sigma.mk i a : Good P) ≠ Sigma.mk j b)
    (bad : B) (x : Sample P) (p : RootPair) :
    Incident (goodPairEdge P B (Sigma.mk i a) (Sigma.mk j b) hab) (badTriangle P B bad x p) ↔
      (x i = a ∧ (p.val.1 = i ∨ p.val.2 = i)) ∧
      (x j = b ∧ (p.val.1 = j ∨ p.val.2 = j)) := by
  change {Sum.inl (Sigma.mk i a),Sum.inl (Sigma.mk j b)} ⊆
    insert (Sum.inr bad) (sampleEdge P B x p).val ↔ _
  rw [insert_subset_iff,singleton_subset_iff]
  simp [point_mem_sampleEdge]

def badPairEdge (x y : B) (h : x ≠ y) : Edge (Vertex P B) :=
  pairEdge (Sum.inr x) (Sum.inr y) (fun hh => h (Sum.inr.inj hh))

theorem bad_bad_not_incident (b d : B) (hbd : b ≠ d)
    (bad : B) (x : Sample P) (p : RootPair) :
    ¬ Incident (badPairEdge P B b d hbd) (badTriangle P B bad x p) := by
  intro h
  have hb := h (show Sum.inr b ∈ (badPairEdge P B b d hbd).val by simp [badPairEdge,pairEdge])
  have hd := h (show Sum.inr d ∈ (badPairEdge P B b d hbd).val by simp [badPairEdge,pairEdge])
  have hbeq : b = bad := by simpa [badTriangle,edgeVertexTriangle,bad_not_mem_sampleEdge] using hb
  have hdeq : d = bad := by simpa [badTriangle,edgeVertexTriangle,bad_not_mem_sampleEdge] using hd
  exact hbd (hbeq.trans hdeq.symm)

end
end Jacobson.Pentagon.BadModel

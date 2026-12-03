import Jacobson.PentagonSigmaWeights
import Mathlib.Tactic

namespace Jacobson.Pentagon.SigmaModel
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

variable (P : Fin 5 → Type*) [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
  [∀ i, Nonempty (P i)]
variable (χ : Coloring (Vertex P)) (c : Color)

def adjacentEdge (i : Fin 5) (a : P i) (b : P (i+1)) : Edge (Vertex P) :=
  pairEdge (Sigma.mk i a) (Sigma.mk (i+1) b)
    (fun h => next_ne i (congrArg Sigma.fst h).symm)

theorem adjacent_not_internal (i : Fin 5) (a : P i) (b : P (i+1)) :
    ¬ ClassInternal Sigma.fst (adjacentEdge P i a b) := by
  intro h
  have ht := h (Sigma.mk i a) (by simp [adjacentEdge,pairEdge])
    (Sigma.mk (i+1) b) (by simp [adjacentEdge,pairEdge])
  exact next_ne i ht.symm

theorem incident_origin_support (i : Fin 5) (a : P i) (b : P (i+1))
    (o : Origin P χ c) (z : PartAux P o.fst)
    (h : Incident (adjacentEdge P i a b) (candidateTriangle P o z)) :
    o.fst = i ∨ o.fst = i+1 := by
  have hc := (pair_incident_attached_iff (originEdge P o) (auxiliaryVertex P o.fst z)
    (auxiliary_not_mem P o z) (Sigma.mk i a) (Sigma.mk (i+1) b) _).mp h
  rcases hc with he | ⟨haux,hb⟩ | ⟨haux,ha⟩
  · have hi := origin_class_internal Sigma.fst o.fst (originEdge P o)
      (fun x hx => origin_label P o x hx)
    have hf : ClassInternal Sigma.fst (adjacentEdge P i a b) := by
      change ClassInternal Sigma.fst (pairEdge (Sigma.mk i a) (Sigma.mk (i+1) b) _)
      rw [he]
      exact hi
    exact (adjacent_not_internal P i a b hf).elim
  · exact Or.inr (origin_label P o _ hb).symm
  · exact Or.inl (origin_label P o _ ha).symm

theorem local_origin_mem_same (i : Fin 5) (e : LocalEdge P χ c i) (x : P i) :
    (Sigma.mk i x : Vertex P) ∈ (originEdge P ⟨i,e⟩).val ↔ x ∈ e.val.val := by
  change (Sigma.mk i x : Vertex P) ∈ (mapEdge (partEmbedding P i) e.val).val ↔ _
  rw [mem_mapEdge]
  constructor
  · rintro ⟨a,ha,hax⟩
    have heq : a = x := (partEmbedding P i).injective hax
    simpa [heq] using ha
  · exact fun hx => ⟨x,hx,rfl⟩

theorem local_origin_not_mem_other (i : Fin 5) (e : LocalEdge P χ c i)
    (j : Fin 5) (x : P j) (hji : j ≠ i) :
    (Sigma.mk j x : Vertex P) ∉ (originEdge P ⟨i,e⟩).val := by
  intro hm
  exact hji (origin_label P ⟨i,e⟩ _ hm)

theorem sigmaPoint_eq (i : Fin 5) (x y : P i) :
    (Sigma.mk i x : Vertex P) = Sigma.mk i y ↔ x = y := by simp

theorem sigmaPoint_ne (i j : Fin 5) (x : P i) (y : P j) (hij : i ≠ j) :
    (Sigma.mk i x : Vertex P) ≠ Sigma.mk j y := fun h => hij (congrArg Sigma.fst h)

theorem incident_same_right (i : Fin 5) (a : P i) (b z : P (i+1))
    (e : LocalEdge P χ c i) :
    Incident (adjacentEdge P i a b) (candidateTriangle P ⟨i,e⟩ (Sum.inr z)) ↔
      a ∈ e.val.val ∧ z = b := by
  change {Sigma.mk i a,Sigma.mk (i+1) b} ⊆
    insert (Sigma.mk (i+1) z) (originEdge P ⟨i,e⟩).val ↔ _
  rw [insert_subset_iff,singleton_subset_iff]
  simp only [mem_insert,local_origin_mem_same,sigmaPoint_eq]
  simp [sigmaPoint_ne P i (i+1) a z (Ne.symm (next_ne i)),
    local_origin_not_mem_other P χ c i e (i+1) b (next_ne i),eq_comm]

theorem incident_same_left (i : Fin 5) (a : P i) (b : P (i+1)) (z : P (i-1))
    (e : LocalEdge P χ c i) :
    ¬ Incident (adjacentEdge P i a b) (candidateTriangle P ⟨i,e⟩ (Sum.inl z)) := by
  intro h
  have hy := h (show Sigma.mk (i+1) b ∈ (adjacentEdge P i a b).val by simp [adjacentEdge,pairEdge])
  change Sigma.mk (i+1) b ∈ insert (Sigma.mk (i-1) z) (originEdge P ⟨i,e⟩).val at hy
  rcases mem_insert.mp hy with heq | hm
  · exact prev_ne_next i (congrArg Sigma.fst heq).symm
  · exact local_origin_not_mem_other P χ c i e (i+1) b (next_ne i) hm

theorem sum_two_support {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → ℝ) (i j : I) (hij : i ≠ j)
    (hzero : ∀ k, k ≠ i → k ≠ j → f k = 0) :
    (∑ k, f k) = f i+f j := by
  have ht : (∑ k ∈ ({i,j} : Finset I), f k) = ∑ k, f k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    have hn : k ≠ i ∧ k ≠ j := by simpa using hk
    exact hzero k hn.1 hn.2
  simpa [hij] using ht.symm

def previousEdge (j : Fin 5) (a : P (j-1)) (b : P j) : Edge (Vertex P) :=
  pairEdge (Sigma.mk (j-1) a) (Sigma.mk j b)
    (fun h => prev_ne j (congrArg Sigma.fst h))

theorem incident_previous_left (j : Fin 5) (a z : P (j-1)) (b : P j)
    (e : LocalEdge P χ c j) :
    Incident (previousEdge P j a b) (candidateTriangle P ⟨j,e⟩ (Sum.inl z)) ↔
      b ∈ e.val.val ∧ z = a := by
  change {Sigma.mk (j-1) a,Sigma.mk j b} ⊆
    insert (Sigma.mk (j-1) z) (originEdge P ⟨j,e⟩).val ↔ _
  rw [insert_subset_iff,singleton_subset_iff]
  simp only [mem_insert,local_origin_mem_same,sigmaPoint_eq]
  simp [sigmaPoint_ne P j (j-1) b z (Ne.symm (prev_ne j)),
    local_origin_not_mem_other P χ c j e (j-1) a (prev_ne j),eq_comm,and_comm]

theorem incident_previous_right (j : Fin 5) (a : P (j-1)) (b : P j) (z : P (j+1))
    (e : LocalEdge P χ c j) :
    ¬ Incident (previousEdge P j a b) (candidateTriangle P ⟨j,e⟩ (Sum.inr z)) := by
  intro h
  have hx := h (show Sigma.mk (j-1) a ∈ (previousEdge P j a b).val by simp [previousEdge,pairEdge])
  change Sigma.mk (j-1) a ∈ insert (Sigma.mk (j+1) z) (originEdge P ⟨j,e⟩).val at hx
  rcases mem_insert.mp hx with heq | hm
  · exact prev_ne_next j (congrArg Sigma.fst heq)
  · exact local_origin_not_mem_other P χ c j e (j-1) a (prev_ne j) hm

variable (D : CyclicAllocationData (internalDensity P χ c))

theorem same_class_sum (i : Fin 5) (a : P i) (b : P (i+1)) :
    (∑ e : LocalEdge P χ c i, ∑ z : PartAux P i,
      if Incident (adjacentEdge P i a b) (candidateTriangle P ⟨i,e⟩ z)
        then auxiliaryWeight P χ c D i z else 0) =
    ∑ e : LocalEdge P χ c i, ∑ z : P (i+1), if a ∈ e.val.val ∧ z = b then
      cyclicAuxiliaryWeight (internalDegree P χ c (i+1)) (partSize P (i+1))
        (internalDensity P χ c (i+1)) (D.share i) z else 0 := by
  simp [Fintype.sum_sum_type,incident_same_left,incident_same_right,auxiliaryWeight]

theorem previous_class_sum (j : Fin 5) (a : P (j-1)) (b : P j) :
    (∑ e : LocalEdge P χ c j, ∑ z : PartAux P j,
      if Incident (previousEdge P j a b) (candidateTriangle P ⟨j,e⟩ z)
        then auxiliaryWeight P χ c D j z else 0) =
    ∑ e : LocalEdge P χ c j, ∑ z : P (j-1), if b ∈ e.val.val ∧ z = a then
      cyclicAuxiliaryWeight (internalDegree P χ c (j-1)) (partSize P (j-1))
        (internalDensity P χ c (j-1)) (1-D.share j) z else 0 := by
  simp [Fintype.sum_sum_type,incident_previous_left,incident_previous_right,auxiliaryWeight]

theorem next_class_sum (i : Fin 5) (a : P i) (b : P (i+1)) :
    (∑ e : LocalEdge P χ c (i+1), ∑ z : PartAux P (i+1),
      if Incident (adjacentEdge P i a b) (candidateTriangle P ⟨i+1,e⟩ z)
        then auxiliaryWeight P χ c D (i+1) z else 0) =
    ∑ e : LocalEdge P χ c (i+1), ∑ z : P i, if b ∈ e.val.val ∧ z = a then
      cyclicAuxiliaryWeight (internalDegree P χ c i) (partSize P i)
        (internalDensity P χ c i) (1-D.share (i+1)) z else 0 := by
  fin_cases i
  · exact previous_class_sum P χ c D 1 a b
  · exact previous_class_sum P χ c D 2 a b
  · exact previous_class_sum P χ c D 3 a b
  · exact previous_class_sum P χ c D 4 a b
  · exact previous_class_sum P χ c D 0 a b

end
end Jacobson.Pentagon.SigmaModel

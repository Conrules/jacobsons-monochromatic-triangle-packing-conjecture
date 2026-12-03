import Jacobson.PentagonSigmaCross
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
variable (D : CyclicAllocationData (internalDensity P χ c))

def rawLoad (f : Edge (Vertex P)) : ℝ :=
  ∑ o : Origin P χ c, ∑ a : PartAux P o.fst,
    if Incident f (candidateTriangle P o a) then candidateWeight P χ c D o a else 0

theorem adjacent_raw_formula (i : Fin 5) (a : P i) (b : P (i+1)) :
    rawLoad P χ c D (adjacentEdge P i a b) =
    (partSize P i/partSize P (i+1))*D.share i*internalDegree P χ c i a*
      (1+(109/200 : ℝ)*(internalDensity P χ c (i+1)-internalDegree P χ c (i+1) b))+
    (partSize P (i+1)/partSize P i)*(1-D.share (i+1))*internalDegree P χ c (i+1) b*
      (1+(109/200 : ℝ)*(internalDensity P χ c i-internalDegree P χ c i a)) := by
  let F : Fin 5 → ℝ := fun k => ∑ e : LocalEdge P χ c k, ∑ z : PartAux P k,
    if Incident (adjacentEdge P i a b) (candidateTriangle P ⟨k,e⟩ z)
      then auxiliaryWeight P χ c D k z else 0
  have hexpand : rawLoad P χ c D (adjacentEdge P i a b) = ∑ k, F k := by
    unfold rawLoad
    rw [Fintype.sum_sigma]
    rfl
  rw [hexpand,sum_two_support F i (i+1) (Ne.symm (next_ne i))]
  · dsimp only [F]
    rw [same_class_sum P χ c D i a b,next_class_sum P χ c D i a b]
    rw [cyclic_directed_candidate_cross_load
      (fun (e : LocalEdge P χ c i) x => x ∈ e.val.val)
      (internalDegree P χ c (i+1)) (partSize P i) (partSize P (i+1))
      (internalDensity P χ c (i+1)) (D.share i)
      (ne_of_gt (partSize_pos P i)) (ne_of_gt (partSize_pos P (i+1))) a b]
    rw [cyclic_directed_candidate_cross_load
      (fun (e : LocalEdge P χ c (i+1)) x => x ∈ e.val.val)
      (internalDegree P χ c i) (partSize P (i+1)) (partSize P i)
      (internalDensity P χ c i) (1-D.share (i+1))
      (ne_of_gt (partSize_pos P (i+1))) (ne_of_gt (partSize_pos P i)) b a]
    rfl
  · intro k hki hkn
    apply Finset.sum_eq_zero
    intro e _
    apply Finset.sum_eq_zero
    intro z _
    apply if_neg
    intro h
    exact (incident_origin_support P χ c i a b ⟨k,e⟩ z h).elim hki hkn

theorem adjacent_raw_capacity (R : ℝ) (hR : 0 ≤ R)
    (hratio : ∀ i, partSize P i/partSize P (i+1) ≤ R ∧
      partSize P (i+1)/partSize P i ≤ R)
    (i : Fin 5) (a : P i) (b : P (i+1)) :
    rawLoad P χ c D (adjacentEdge P i a b) ≤ R*(773/1000 : ℝ) := by
  have hleft : 0 ≤ D.share i*internalDegree P χ c i a*
      (1+(109/200 : ℝ)*(internalDensity P χ c (i+1)-internalDegree P χ c (i+1) b)) := by
    apply mul_nonneg (mul_nonneg (D.unit i).1.le (degree_nonnegative P χ c i a))
    exact biased_auxiliary_weight_nonnegative _ _ _ (degree_le_one P χ c (i+1) b)
      (density_range P χ c (i+1)).1 (by norm_num) (by norm_num)
  have hright : 0 ≤ (1-D.share (i+1))*internalDegree P χ c (i+1) b*
      (1+(109/200 : ℝ)*(internalDensity P χ c i-internalDegree P χ c i a)) := by
    apply mul_nonneg (mul_nonneg (by linarith [(D.unit (i+1)).2])
      (degree_nonnegative P χ c (i+1) b))
    exact biased_auxiliary_weight_nonnegative _ _ _ (degree_le_one P χ c i a)
      (density_range P χ c i).1 (by norm_num) (by norm_num)
  have h := unequal_part_load _ _
    (partSize P i/partSize P (i+1)) (partSize P (i+1)/partSize P i) R (773/1000)
    hleft hright (hratio i).1 (hratio i).2 hR
    (D.load i _ _ (degree_nonnegative P χ c i a) (degree_le_one P χ c i a)
      (degree_nonnegative P χ c (i+1) b) (degree_le_one P χ c (i+1) b))
  rw [adjacent_raw_formula P χ c D]
  convert h using 1 <;> ring

theorem crossToAux_right_adjacent (i : Fin 5) (x : P i) (z : P (i+1)) :
    crossToAux P i x (Sum.inr z) = adjacentEdge P i x z :=
  pairEdge_symm _ _ _

theorem crossToAux_left_adjacent (i : Fin 5) (x : P i) (z : P (i-1)) :
    ∃ (j : Fin 5) (a : P j) (b : P (j+1)), crossToAux P i x (Sum.inl z) = adjacentEdge P j a b := by
  fin_cases i
  · exact ⟨4,z,x,rfl⟩
  · exact ⟨0,z,x,rfl⟩
  · exact ⟨1,z,x,rfl⟩
  · exact ⟨2,z,x,rfl⟩
  · exact ⟨3,z,x,rfl⟩

theorem supported_cross_is_adjacent (f : Edge (Vertex P)) (hf : ¬ ClassInternal Sigma.fst f)
    (o : Origin P χ c) (a : PartAux P o.fst) (h : Incident f (candidateTriangle P o a)) :
    ∃ (i : Fin 5) (x : P i) (y : P (i+1)), f = adjacentEdge P i x y := by
  rcases (incident_edgeVertexTriangle_iff _ _ _ _).mp h with horigin | ⟨b,hb⟩
  · have hi := origin_class_internal Sigma.fst o.fst (originEdge P o)
      (fun x hx => origin_label P o x hx)
    exact (hf (horigin ▸ hi)).elim
  · obtain ⟨x,hx,hxb⟩ := (mem_mapEdge _ _ _).mp b.property
    change (Sigma.mk o.fst x : Vertex P) = b.val at hxb
    have heq : f = crossToAux P o.fst x a := by
      rw [hb]
      apply Subtype.ext
      simp [attachedCrossEdge,crossToAux,pairEdge,hxb]
    cases a with
    | inl z =>
      obtain ⟨j,x',y',hh⟩ := crossToAux_left_adjacent P o.fst x z
      exact ⟨j,x',y',heq.trans hh⟩
    | inr z => exact ⟨o.fst,x,z,heq.trans (crossToAux_right_adjacent P o.fst x z)⟩

theorem raw_cross_capacity (R : ℝ) (hR : 0 ≤ R)
    (hratio : ∀ i, partSize P i/partSize P (i+1) ≤ R ∧
      partSize P (i+1)/partSize P i ≤ R)
    (f : Edge (Vertex P)) (hf : ¬ ClassInternal Sigma.fst f) :
    rawLoad P χ c D f ≤ R*(773/1000 : ℝ) := by
  by_cases hp : ∃ (i : Fin 5) (x : P i) (y : P (i+1)), f = adjacentEdge P i x y
  · obtain ⟨i,x,y,rfl⟩ := hp
    exact adjacent_raw_capacity P χ c D R hR hratio i x y
  · have hz : rawLoad P χ c D f = 0 := by
      apply Finset.sum_eq_zero
      intro o _
      apply Finset.sum_eq_zero
      intro a _
      apply if_neg
      intro h
      exact hp (supported_cross_is_adjacent P χ c f hf o a h)
    rw [hz]
    positivity

end
end Jacobson.Pentagon.SigmaModel


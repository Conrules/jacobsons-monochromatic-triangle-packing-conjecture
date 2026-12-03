import Jacobson.PentagonSigmaModel
import Jacobson.PentagonDeletionBound
import Mathlib.Tactic

namespace Jacobson.Pentagon.SigmaModel
open Finset
open scoped BigOperators
noncomputable section

variable (P : Fin 5 → Type*) [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
  [∀ i, Nonempty (P i)]
variable (χ : Coloring (Vertex P)) (c : Color)

theorem density_range (i : Fin 5) :
    0 ≤ internalDensity P χ c i ∧ internalDensity P χ c i ≤ 1 := by
  have hpos : 0 ≤ ∑ a, internalDegree P χ c i a :=
    Finset.sum_nonneg (fun a _ => degree_nonnegative P χ c i a)
  have hupper : (∑ a, internalDegree P χ c i a) ≤ partSize P i := by
    calc
      _ ≤ ∑ _a : P i, (1 : ℝ) := Finset.sum_le_sum (fun a _ => degree_le_one P χ c i a)
      _ = partSize P i := by simp [partSize]
  rw [degree_mean P χ c i] at hpos hupper
  refine ⟨nonneg_of_mul_nonneg_right hpos (partSize_pos P i),?_⟩
  exact (mul_le_mul_iff_right₀ (partSize_pos P i)).mp (by nlinarith only [hupper])

theorem allocation_exists
    (hcap : (∑ i, internalDensity P χ c i) ≤ (11/4 : ℝ)) :
    Nonempty (CyclicAllocationData (internalDensity P χ c)) :=
  exists_cyclicAllocationData _ (density_range P χ c) hcap

variable (D : CyclicAllocationData (internalDensity P χ c))

def auxiliaryWeight (i : Fin 5) : PartAux P i → ℝ := Sum.elim
  (cyclicAuxiliaryWeight (internalDegree P χ c (i-1)) (partSize P (i-1))
    (internalDensity P χ c (i-1)) (1-D.share i))
  (cyclicAuxiliaryWeight (internalDegree P χ c (i+1)) (partSize P (i+1))
    (internalDensity P χ c (i+1)) (D.share i))

def candidateWeight (o : Origin P χ c) : PartAux P o.fst → ℝ :=
  auxiliaryWeight P χ c D o.fst

theorem auxiliaryWeight_nonnegative (i : Fin 5) (a : PartAux P i) :
    0 ≤ auxiliaryWeight P χ c D i a := by
  cases a with
  | inl a =>
    exact cyclicAuxiliaryWeight_nonnegative _ _ _ _ (partSize_pos P (i-1))
      (density_range P χ c (i-1)).1 (by linarith [(D.unit i).2])
      (degree_le_one P χ c (i-1)) a
  | inr a =>
    exact cyclicAuxiliaryWeight_nonnegative _ _ _ _ (partSize_pos P (i+1))
      (density_range P χ c (i+1)).1 (D.unit i).1.le
      (degree_le_one P χ c (i+1)) a

theorem auxiliaryWeight_total (i : Fin 5) :
    (∑ a, auxiliaryWeight P χ c D i a) = 1 := by
  simp only [auxiliaryWeight,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rw [cyclicAuxiliaryWeight_total _ _ _ _ (ne_of_gt (partSize_pos P (i-1)))
    rfl (degree_mean P χ c (i-1))]
  rw [cyclicAuxiliaryWeight_total _ _ _ _ (ne_of_gt (partSize_pos P (i+1)))
    rfl (degree_mean P χ c (i+1))]
  ring

theorem auxiliaryWeight_point_bound (s : ℝ) (hs : 0 < s)
    (hmin : ∀ i, s ≤ partSize P i) (i : Fin 5) (a : PartAux P i) :
    auxiliaryWeight P χ c D i a ≤ (773/1000 : ℝ)/s := by
  cases a with
  | inl a =>
    exact (D.left_point _ _ i (partSize_pos P (i-1)) (degree_nonnegative P χ c (i-1)) a).trans
      (div_le_div_of_nonneg_left (by norm_num) hs (hmin (i-1)))
  | inr a =>
    exact (D.right_point _ _ i (partSize_pos P (i+1)) (degree_nonnegative P χ c (i+1)) a).trans
      (div_le_div_of_nonneg_left (by norm_num) hs (hmin (i+1)))

def crossToAux (i : Fin 5) (x : P i) (a : PartAux P i) : Edge (Vertex P) :=
  pairEdge (auxiliaryVertex P i a) (Sigma.mk i x)
    (fun h => auxiliary_label_ne P i a (congrArg Sigma.fst h))

def wrongAuxCount (i : Fin 5) (x : P i) : ℝ :=
  ∑ a : PartAux P i, if χ (crossToAux P i x a) = c then 0 else 1

theorem valid_iff_local (o : Origin P χ c) (a : PartAux P o.fst) :
    candidateValid P o a ↔
      ∀ x : o.snd.val.val, χ (crossToAux P o.fst x.val a) = c := by
  constructor
  · intro h x
    let b : (originEdge P o).val := ⟨partEmbedding P o.fst x.val,
      (mem_mapEdge _ _ _).mpr ⟨x.val,x.property,rfl⟩⟩
    exact h b
  · intro h b
    obtain ⟨x,hx,hxb⟩ := (mem_mapEdge _ _ _).mp b.property
    change (Sigma.mk o.fst x : Vertex P) = b.val at hxb
    have ht := h ⟨x,hx⟩
    simpa only [crossToAux,attachedCrossEdge,hxb] using ht

theorem candidate_deleted_bound (s g : ℝ) (hs : 0 < s)
    (hmin : ∀ i, s ≤ partSize P i)
    (hwrong : ∀ i x, wrongAuxCount P χ c i x ≤ g)
    (o : Origin P χ c) :
    Dependent.deletedMass (candidateWeight P χ c D) (candidateValid P (χ := χ) (c := c)) o ≤
      2*(773/1000 : ℝ)*g/s := by
  have h := finite_union_deleted_weight_bound
    (auxiliaryWeight P χ c D o.fst)
    (fun (x : o.snd.val.val) a => χ (crossToAux P o.fst x.val a) = c)
    ((773/1000 : ℝ)/s) g (by positivity)
    (auxiliaryWeight_nonnegative P χ c D o.fst)
    (auxiliaryWeight_point_bound P χ c D s hs hmin o.fst)
    (fun x => hwrong o.fst x.val)
  have hcard : Fintype.card ↥o.snd.val.val = 2 := by simpa using o.snd.val.property
  rw [hcard] at h
  have heq : Dependent.deletedMass (candidateWeight P χ c D)
      (candidateValid P (χ := χ) (c := c)) o =
      ∑ a, if ∀ x : o.snd.val.val, χ (crossToAux P o.fst x.val a) = c then 0
        else auxiliaryWeight P χ c D o.fst a := by
    unfold Dependent.deletedMass candidateWeight
    simp_rw [valid_iff_local P χ c]
  rw [heq]
  convert h using 1 <;> ring

end
end Jacobson.Pentagon.SigmaModel

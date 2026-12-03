
import Jacobson.PentagonGoodFamily

/-! Uniform auxiliary weights for the case when one color has many
internal edges. Each origin in part i sends weight s/nᵢ in total. -/
namespace Jacobson.Pentagon.SigmaModel

open Finset
open scoped BigOperators

noncomputable section

variable (P : Fin 5 → Type*) [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
  [∀ i, Nonempty (P i)]
variable (χ : Coloring (Vertex P)) (c : Color)

def uniformAuxWeight (s : ℝ) (i : Fin 5) : PartAux P i → ℝ :=
  Sum.elim (fun _ => s/(2*partSize P i*partSize P (i-1)))
    (fun _ => s/(2*partSize P i*partSize P (i+1)))

theorem uniformAuxWeight_nonneg (s : ℝ) (hs : 0 ≤ s) (i : Fin 5) (a : PartAux P i) :
    0 ≤ uniformAuxWeight P s i a := by
  cases a <;> simp only [uniformAuxWeight,Sum.elim_inl,Sum.elim_inr]
  all_goals apply div_nonneg hs
  all_goals exact mul_nonneg (mul_nonneg (by norm_num) (partSize_pos P _).le) (partSize_pos P _).le

theorem uniformAuxWeight_total (s : ℝ) (i : Fin 5) :
    (∑ a, uniformAuxWeight P s i a) = s/partSize P i := by
  simp only [Fintype.sum_sum_type,uniformAuxWeight,Sum.elim_inl,Sum.elim_inr,
    sum_const,card_univ,nsmul_eq_mul]
  change partSize P (i-1)*(s/(2*partSize P i*partSize P (i-1)))+
    partSize P (i+1)*(s/(2*partSize P i*partSize P (i+1))) = _
  field_simp [(partSize_pos P i).ne',(partSize_pos P (i-1)).ne',(partSize_pos P (i+1)).ne']
  ring

def uniformCandidateMass (s : ℝ) (i : CandidateIndex P χ c) : ℝ :=
  uniformAuxWeight P s i.1.fst i.2

def uniformLoad (s : ℝ) (f : Edge (Vertex P)) : ℝ :=
  ∑ i : CandidateIndex P χ c, if Incident f (indexedTriangle P χ c i) then
    uniformCandidateMass P χ c s i else 0

theorem uniformLoad_internal (s : ℝ) (hmin : ∀ i, s ≤ partSize P i)
    (f : Edge (Vertex P)) (hf : ClassInternal Sigma.fst f) :
    uniformLoad P χ c s f ≤ 1 := by
  unfold uniformLoad uniformCandidateMass indexedTriangle
  rw [Fintype.sum_sigma]
  simp only [candidate_internal_incident P f hf]
  have hp (o : Origin P χ c) :
      (∑ a : PartAux P o.fst, if originEdge P o = f then uniformAuxWeight P s o.fst a else 0) ≤
        if originEdge P o = f then (1:ℝ) else 0 := by
    split_ifs with h
    · rw [uniformAuxWeight_total,div_le_one (partSize_pos P _)]
      exact hmin _
    · simp
  have hcard : ((univ : Finset (Origin P χ c)).filter (fun o => originEdge P o = f)).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    exact origin_injective P ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have H := sum_le_sum (s := univ) (fun o _ => hp o)
  rw [← sum_filter] at H
  simp only [sum_const,nsmul_eq_mul,mul_one] at H
  exact H.trans (by exact_mod_cast hcard)

private theorem constant_direction_load (i : Fin 5) (a : P i)
    {Y : Type*} [Fintype Y] [DecidableEq Y] (b : Y) (A : ℝ) :
    (∑ e : LocalEdge P χ c i, ∑ z : Y, if a ∈ e.val.val ∧ z = b then A else 0) =
      partSize P i*internalDegree P χ c i a*A := by
  have h (e : LocalEdge P χ c i) :
      (∑ z : Y, if a ∈ e.val.val ∧ z = b then A else 0) =
        (if a ∈ e.val.val then (1:ℝ) else 0)*A := by
    by_cases ha : a ∈ e.val.val <;> simp [ha]
  simp only [h,← sum_mul,internalDegree,normalizedIncidenceDegree]
  field_simp [(partSize_pos P i).ne']

private theorem prev_uniform (s : ℝ) (j : Fin 5) (a : P (j-1)) (b : P j) :
    (∑ e : LocalEdge P χ c j, ∑ z : PartAux P j,
      if Incident (previousEdge P j a b) (candidateTriangle P ⟨j,e⟩ z)
        then uniformAuxWeight P s j z else 0) =
      internalDegree P χ c j b*(s/(2*partSize P (j-1))) := by
  simp only [Fintype.sum_sum_type,incident_previous_left,incident_previous_right,
    uniformAuxWeight,Sum.elim_inl,Sum.elim_inr,if_false,sum_const_zero,add_zero]
  rw [constant_direction_load]
  field_simp [(partSize_pos P j).ne',(partSize_pos P (j-1)).ne']

private theorem next_uniform (s : ℝ) (i : Fin 5) (a : P i) (b : P (i+1)) :
    (∑ e : LocalEdge P χ c (i+1), ∑ z : PartAux P (i+1),
      if Incident (adjacentEdge P i a b) (candidateTriangle P ⟨i+1,e⟩ z)
        then uniformAuxWeight P s (i+1) z else 0) =
      internalDegree P χ c (i+1) b*(s/(2*partSize P i)) := by
  fin_cases i
  · exact prev_uniform P χ c s 1 a b
  · exact prev_uniform P χ c s 2 a b
  · exact prev_uniform P χ c s 3 a b
  · exact prev_uniform P χ c s 4 a b
  · exact prev_uniform P χ c s 0 a b

theorem uniformLoad_adjacent (s : ℝ) (hs : 0 ≤ s) (hmin : ∀ i, s ≤ partSize P i)
    (i : Fin 5) (a : P i) (b : P (i+1)) :
    uniformLoad P χ c s (adjacentEdge P i a b) ≤ 1 := by
  let F : Fin 5 → ℝ := fun j => ∑ e : LocalEdge P χ c j, ∑ z : PartAux P j,
    if Incident (adjacentEdge P i a b) (candidateTriangle P ⟨j,e⟩ z)
      then uniformAuxWeight P s j z else 0
  have he : uniformLoad P χ c s (adjacentEdge P i a b) = ∑ j, F j := by
    unfold uniformLoad uniformCandidateMass indexedTriangle
    rw [Fintype.sum_sigma,Fintype.sum_sigma]
  rw [he,sum_two_support F i (i+1) (Ne.symm (next_ne i))]
  · dsimp only [F]
    rw [next_uniform P χ c s i a b]
    have hprev :
        (∑ e : LocalEdge P χ c i, ∑ z : PartAux P i,
          if Incident (adjacentEdge P i a b) (candidateTriangle P ⟨i,e⟩ z)
            then uniformAuxWeight P s i z else 0) =
          internalDegree P χ c i a*(s/(2*partSize P (i+1))) := by
      simp only [Fintype.sum_sum_type,incident_same_left,incident_same_right,
        uniformAuxWeight,Sum.elim_inl,Sum.elim_inr,if_false,sum_const_zero,zero_add]
      rw [constant_direction_load]
      field_simp [(partSize_pos P i).ne',(partSize_pos P (i+1)).ne']
    rw [hprev]
    have hpiece (j : Fin 5) : s/(2*partSize P j) ≤ 1/2 := by
      apply (div_le_iff₀ (by linarith only [partSize_pos P j] : 0 < 2*partSize P j)).2
      linarith only [hmin j]
    have hbound (j k : Fin 5) (x : P j) :
        internalDegree P χ c j x*(s/(2*partSize P k)) ≤ 1/2 := by
      have hn : 0 ≤ s/(2*partSize P k) := div_nonneg hs (by linarith only [partSize_pos P k])
      exact (mul_le_mul_of_nonneg_right (degree_le_one P χ c j x) hn).trans
        (by simpa only [one_mul] using hpiece k)
    linarith only [hbound i (i+1) a,hbound (i+1) i b]
  · intro j hji hjn
    apply sum_eq_zero
    intro e _
    apply sum_eq_zero
    intro z _
    exact if_neg (fun h => (incident_origin_support P χ c i a b ⟨j,e⟩ z h).elim hji hjn)

theorem uniformLoad_le_one (s : ℝ) (hs : 0 ≤ s) (hmin : ∀ i, s ≤ partSize P i)
    (e : Edge (Vertex P)) : uniformLoad P χ c s e ≤ 1 := by
  classical
  by_cases hi : ClassInternal Sigma.fst e
  · exact uniformLoad_internal P χ c s hmin e hi
  · by_cases hav : ∃ a : CandidateIndex P χ c, Incident e (indexedTriangle P χ c a)
    · obtain ⟨⟨o,a⟩,ha⟩ := hav
      obtain ⟨i,x,y,rfl⟩ := supported_cross_is_adjacent P χ c e hi o a ha
      exact uniformLoad_adjacent P χ c s hs hmin i x y
    · unfold uniformLoad
      have h (a : CandidateIndex P χ c) : ¬ Incident e (indexedTriangle P χ c a) :=
        fun hh => hav ⟨a,hh⟩
      simp [h]

end

end Jacobson.Pentagon.SigmaModel


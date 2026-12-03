
import Jacobson.PentagonDenseLoad

/-! Pack the surviving uniform candidates, charging each deleted candidate
to an actual wrong cross edge. No per-vertex deletion bound is needed. -/
namespace Jacobson.Pentagon.SigmaModel

open Finset
open scoped BigOperators

noncomputable section

variable (P : Fin 5 → Type*) [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
  [∀ i, Nonempty (P i)]
variable (χ : Coloring (Vertex P)) (c : Color)

theorem uniformTotal (s : ℝ) :
    (∑ i : CandidateIndex P χ c, uniformCandidateMass P χ c s i) =
      (s/2)*∑ j, (internalDensity P χ c j)*(partSize P j) := by
  unfold uniformCandidateMass
  rw [Fintype.sum_sigma]
  simp only [uniformAuxWeight_total]
  rw [Fintype.sum_sigma,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe,internalDensity]
  field_simp [(partSize_pos P _).ne']


def adjacentWrong : Finset (Edge (Vertex P)) := by
  classical
  exact univ.filter (fun e => χ e ≠ c ∧
    ∃ i : Fin 5, ∃ a : P i, ∃ b : P (i+1), e = adjacentEdge P i a b)

theorem invalid_has_wrong (v : CandidateIndex P χ c)
    (h : ¬ candidateValid P v.1 v.2) :
    ∃ e ∈ adjacentWrong P χ c, Incident e (indexedTriangle P χ c v) := by
  classical
  obtain ⟨b,hb⟩ := not_forall.mp h
  let e := attachedCrossEdge (originEdge P v.1) (auxiliaryVertex P v.1.fst v.2)
    (auxiliary_not_mem P v.1 v.2) b
  have hit : Incident e (indexedTriangle P χ c v) :=
    cross_incident_edgeVertexTriangle _ _ _ _
  obtain ⟨x,hx,he⟩ := (mem_mapEdge _ _ _).mp b.property
  have h' : e = crossToAux P v.1.fst x v.2 := by
    apply Subtype.ext
    change (Sigma.mk v.1.fst x : Vertex P) = b.val at he
    simp [e,attachedCrossEdge,crossToAux,pairEdge,← he]
  refine ⟨e,mem_filter.2 ⟨mem_univ _,hb,?_⟩,hit⟩
  cases a : v.2 with
  | inl z =>
    rw [a] at h'
    obtain ⟨i,u,w,hw⟩ := crossToAux_left_adjacent P v.1.fst x z
    exact ⟨i,u,w,h'.trans hw⟩
  | inr z =>
    rw [a,crossToAux_right_adjacent] at h'
    exact ⟨v.1.fst,x,z,h'⟩

theorem packing_uniform_dense (s : ℝ) (hs : 0 ≤ s) (hmin : ∀ i, s ≤ partSize P i) :
    ∃ w : Triangle (Vertex P) → ℝ, IsFractionalPacking χ c w ∧
      (s/2)*(∑ j, internalDensity P χ c j*partSize P j) -
        ((adjacentWrong P χ c).card:ℝ) ≤ packingMass w := by
  classical
  let J := CandidateIndex P χ c
  let raw (i : J) := uniformCandidateMass P χ c s i
  let valid (i : J) := candidateValid P i.1 i.2
  let mass (i : J) : ℝ := if valid i then raw i else 0
  let deleted (i : J) : ℝ := if valid i then 0 else raw i
  let t := indexedTriangle P χ c
  let E := adjacentWrong P χ c
  have hr (i : J) : 0 ≤ raw i := uniformAuxWeight_nonneg P s hs _ _
  have hm (i : J) : 0 ≤ mass i := by dsimp [mass]; split_ifs <;> simp [hr]
  have hmr (i : J) : mass i ≤ raw i := by dsimp [mass]; split_ifs <;> simp [hr]
  have hd (i : J) : raw i = mass i+deleted i := by
    by_cases h : valid i <;> simp [mass,deleted,h]
  have hspent (i : J) : deleted i ≤ ∑ e ∈ E, if Incident e (t i) then raw i else 0 := by
    have nonneg (e : Edge (Vertex P)) : 0 ≤ if Incident e (t i) then raw i else 0 := by
      split_ifs <;> simp [hr]
    by_cases hi : valid i
    · simp only [deleted,if_pos hi]
      exact sum_nonneg fun e _ => nonneg e
    · obtain ⟨e,he,hit⟩ := invalid_has_wrong P χ c i hi
      have h₁ := single_le_sum (f := fun e => if Incident e (t i) then raw i else 0)
        (fun e _ => nonneg e) he
      have he' : Incident e (t i) := hit
      simpa only [deleted,if_neg hi,if_pos he'] using h₁
  have hbudget : (∑ i : J, deleted i) ≤ (E.card:ℝ) := by
    calc
      _ ≤ ∑ i : J, ∑ e ∈ E, if Incident e (t i) then raw i else 0 :=
        sum_le_sum fun i _ => hspent i
      _ = ∑ e ∈ E, ∑ i : J, if Incident e (t i) then raw i else 0 := sum_comm
      _ ≤ ∑ _e ∈ E, (1:ℝ) := sum_le_sum fun e _ => uniformLoad_le_one P χ c s hs hmin e
      _ = _ := by simp
  refine ⟨transportedWeights t mass,?_,?_⟩
  · apply transported_fractional_packing χ c t mass hm
    · intro i hi
      have hv : valid i := of_not_not (fun no => by simp [mass,no] at hi)
      exact candidate_monochromatic P i.1 i.2 hv
    · intro e
      apply le_trans _ (uniformLoad_le_one P χ c s hs hmin e)
      apply sum_le_sum
      intro i _
      change (if Incident e (t i) then mass i else 0) ≤ if Incident e (t i) then raw i else 0
      by_cases h : Incident e (t i) <;> simp [h,hmr]
  · rw [transported_mass]
    have h := uniformTotal P χ c s
    change (∑ i : J, raw i) = _ at h
    simp only [hd,sum_add_distrib] at h
    linarith only [h,hbudget]

/-- If many parts have large internal density, every part is sufficiently
large, and the total deleted cross-edge charge is small, the uniform
construction alone reaches the target. -/
theorem packing_of_density_gt {n m s a B L : ℝ}
    (hm : 0 ≤ m) (hs : 0 ≤ s) (hA : 0 ≤ a*n-m)
    (hmin : ∀ i, s ≤ partSize P i)
    (hmax : ∀ i, partSize P i ≤ a*n-m)
    (hsum : (∑ i, partSize P i) = n-m)
    (hB : B ≤ 4)
    (hdensity : B ≤ ∑ i, internalDensity P χ c i)
    (hwrong : ((adjacentWrong P χ c).card:ℝ) ≤ L)
    (htarget : n^2/20 ≤ (s/2)*(1-(5-B)*a)*n-L) :
    ∃ w : Triangle (Vertex P) → ℝ, IsFractionalPacking χ c w ∧ n^2/20 ≤ packingMass w := by
  obtain ⟨w,hw,hmass⟩ := packing_uniform_dense P χ c s hs hmin
  have hSum : (∑ i, (1-internalDensity P χ c i)*partSize P i) ≤ (5-B)*(a*n-m) := by
    calc
      _ ≤ ∑ i, (1-internalDensity P χ c i)*(a*n-m) := by
        apply sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hmax i) (sub_nonneg.mpr (density_range P χ c i).2)
      _ ≤ _ := by
        rw [← sum_mul,sum_sub_distrib]
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
        exact mul_le_mul_of_nonneg_right (by linarith only [hdensity]) hA
  have hId (i : Fin 5) : (1-internalDensity P χ c i)*partSize P i =
      partSize P i-internalDensity P χ c i*partSize P i := by ring
  simp only [hId,sum_sub_distrib,hsum] at hSum
  have hb := mul_nonneg (sub_nonneg.mpr hB) hm
  have hh : (1-(5-B)*a)*n ≤ ∑ i, internalDensity P χ c i*partSize P i := by
    nlinarith only [hSum,hb]
  refine ⟨w,hw,htarget.trans ?_⟩
  have h := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ s/2)
  linarith only [h,hwrong,hmass]

end

end Jacobson.Pentagon.SigmaModel


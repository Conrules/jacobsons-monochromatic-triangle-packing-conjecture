import Jacobson.EffectiveSupportFiniteRootRowError
import Jacobson.PentagonReassignment

namespace Jacobson.FiniteModel

open Finset FlagSampling
open scoped BigOperators

variable {V : Type} [Fintype V]

noncomputable def partMass (M : FiniteModel V) (label : V → Fin 5) (i : Fin 5) : ℝ :=
  ∑ x, if label x=i then M.vertexMass x else 0

noncomputable def wrongBetween (M : FiniteModel V) (x y : V) (i j : Fin 5) : ℝ :=
  if i ≠ j ∧ asBool (M.color x y) ≠ Pentagon.red i j then 1 else 0

theorem wrongBetween_bounds (M : FiniteModel V) (x y : V) (i j : Fin 5) :
    0 ≤ M.wrongBetween x y i j ∧ M.wrongBetween x y i j ≤ 1 := by
  unfold wrongBetween
  split <;> norm_num

theorem wrongBetween_symm (M : FiniteModel V) (x y : V) (i j : Fin 5) :
    M.wrongBetween x y i j = M.wrongBetween y x j i := by
  unfold wrongBetween
  rw [M.color_symm y x,Pentagon.red_symmetric j i]
  by_cases h : i=j <;> simp [h,Ne.symm]

noncomputable def wrongCrossMass (M : FiniteModel V) (label : V → Fin 5) : ℝ :=
  M.meanEdge (fun x y => M.wrongBetween x y (label x) (label y))/2

@[simp] theorem pad_partMass (M : FiniteModel V) (s : Color → ℝ)
    (hs : ∀ c, s c ∈ Set.Icc (0:ℝ) 1) (label : V → Fin 5) (i : Fin 5) :
    (M.pad s hs).partMass label i = M.partMass label i := rfl

@[simp] theorem pad_wrongCrossMass (M : FiniteModel V) (s : Color → ℝ)
    (hs : ∀ c, s c ∈ Set.Icc (0:ℝ) 1) (label : V → Fin 5) :
    (M.pad s hs).wrongCrossMass label = M.wrongCrossMass label := rfl

namespace PentagonRoots

variable {M : FiniteModel V}

private def IsGood (r : PentagonRoots M) (x : V) : Prop := ∃ i, Pentagon.Clone (r.attachment x) i

private noncomputable def goodClass (r : PentagonRoots M) (x : V) : Fin 5 := by
  classical
  exact if h : r.IsGood x then Classical.choose h else 0

private theorem goodClass_eq_of_clone (r : PentagonRoots M) {x : V} {i : Fin 5}
    (h : Pentagon.Clone (r.attachment x) i) : r.goodClass x = i := by
  classical
  let hc : r.IsGood x := ⟨i,h⟩
  unfold goodClass
  rw [dif_pos hc]
  exact Pentagon.clone_unique _ _ _ (Classical.choose_spec hc) h

private noncomputable def goodWeight (r : PentagonRoots M) (x : V) : ℝ := ∑ i, r.classWeight i x

private theorem goodWeight_nonneg (r : PentagonRoots M) (x : V) : 0 ≤ r.goodWeight x :=
  Finset.sum_nonneg fun i _ => r.classWeight_nonneg i x

private theorem goodWeight_add_badWeight (r : PentagonRoots M) (x : V) :
    r.goodWeight x+r.badWeight x = M.vertexMass x :=
  r.classWeight_sum_add_badWeight x

private theorem classWeight_eq_good (r : PentagonRoots M) (i : Fin 5) (x : V) :
    r.classWeight i x = if i=r.goodClass x then r.goodWeight x else 0 := by
  classical
  by_cases hg : r.IsGood x
  · obtain ⟨j,hj⟩ := hg
    have hb := r.badWeight_eq_zero_of_clone hj
    have hp := r.goodWeight_add_badWeight x
    rw [hb,add_zero] at hp
    rw [r.goodClass_eq_of_clone hj, hp]
    exact r.classWeight_eq_of_clone hj i
  · have hbad : ∀ j, ¬ Pentagon.Clone (r.attachment x) j := fun j hj => hg ⟨j,hj⟩
    have hp := r.goodWeight_add_badWeight x
    rw [r.badWeight_eq_of_bad hbad,add_eq_right] at hp
    simp only [r.classWeight_eq_zero_of_bad hbad i,hp,ite_self]

private theorem goodWeight_sum (r : PentagonRoots M) : (∑ x, r.goodWeight x) = 1-r.badMass := by
  unfold goodWeight
  rw [Finset.sum_comm]
  exact r.classMass_sum

private theorem wrongBetween_eq_reassignment (M : FiniteModel V) (x y : V) (i j : Fin 5) :
    M.wrongBetween x y i j = (Pentagon.wrongAssignmentCount j (asBool (M.color x y)) i : ℝ) := by
  unfold wrongBetween Pentagon.wrongAssignmentCount
  by_cases h : i=j <;> by_cases h' : asBool (M.color x y) = Pentagon.red i j <;> simp [h,h']

private theorem conditional_good_cross_eq (r : PentagonRoots M) (i : Fin 5) (x : V) :
    r.conditionalWrongGoodMass i x =
      ∑ y, r.goodWeight y*M.wrongBetween x y i (r.goodClass y) := by
  unfold conditionalWrongGoodMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  let j := r.goodClass y
  by_cases hj : j=i
  · have hyp : M.wrongBetween x y i j = 0 := by simp [wrongBetween,hj]
    change _ = r.goodWeight y*M.wrongBetween x y i j
    rw [hyp,mul_zero]
    apply Finset.sum_eq_zero
    intro k hk
    have hn : k ≠ j := by simpa only [hj] using (Finset.mem_erase.1 hk).1
    rw [r.classWeight_eq_good k y,if_neg hn,zero_mul]
  · have he : j ∈ (Finset.univ : Finset (Fin 5)).erase i := Finset.mem_erase.2 ⟨hj,Finset.mem_univ _⟩
    rw [Finset.sum_eq_single_of_mem j he]
    · have hW : r.classWeight j y = r.goodWeight y := by
        simp only [r.classWeight_eq_good, show j = r.goodClass y from rfl, if_true]
      rw [hW]
      change r.goodWeight y*(if asBool (M.color x y) ≠ Pentagon.red i j then 1 else 0) =
        r.goodWeight y*M.wrongBetween x y i j
      simp [wrongBetween, Ne.symm hj]
    · intro k hk hn
      rw [r.classWeight_eq_good k y,if_neg hn,zero_mul]

private theorem choose_good_class_mass (r : PentagonRoots M) (assign : V → Fin 5) :
    ∃ label : V → Fin 5, (∀ x, r.IsGood x → label x = r.goodClass x) ∧
      (∀ x, ¬ r.IsGood x → label x = assign x) := by
  classical
  exact ⟨fun x => if r.IsGood x then r.goodClass x else assign x,
    fun _ h => if_pos h, fun _ h => if_neg h⟩

/-- Reassign all bad atoms on the original finite probability space.
Good atoms remain in the same classes. Their ordered cross-edge cost
is unchanged, and the two new contributions are controlled separately. -/
theorem exists_reassigned_partition (r : PentagonRoots M) :
    ∃ label : V → Fin 5, ∃ added : Fin 5 → ℝ,
      (∀ i, 0 ≤ added i) ∧ (∑ i, added i) = r.badMass ∧
      (∀ i, M.partMass label i = r.classMass i+added i) ∧
      M.wrongCrossMass label ≤ r.wrongGoodOrderedMass/2+(2/5)*r.badMass*(1-r.badMass)+r.badMass^2/2 := by
  classical
  have hEach x := Pentagon.exists_reassignment_cost_le r.goodWeight r.goodClass
    (fun y => asBool (M.color x y))
  choose assign hAssign using hEach
  obtain ⟨label,hGood,hBad⟩ := r.choose_good_class_mass assign
  let added (i : Fin 5) := ∑ x, if label x=i then r.badWeight x else 0
  have hAdded₀ (i : Fin 5) : 0 ≤ added i :=
    Finset.sum_nonneg fun x _ => by split <;> first | exact r.badWeight_nonneg x | exact le_rfl
  have hAddedSum : (∑ i, added i) = r.badMass := by
    change (∑ i : Fin 5, ∑ x, if label x=i then r.badWeight x else 0) = _
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,badMass]
  have hMass (i : Fin 5) : M.partMass label i = r.classMass i+added i := by
    unfold partMass classMass added
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hg : r.IsGood x
    · obtain ⟨j,hj⟩ := hg
      rw [hGood x ⟨j,hj⟩,r.goodClass_eq_of_clone hj,r.classWeight_eq_of_clone hj i,
        r.badWeight_eq_zero_of_clone hj,ite_self,add_zero]
      by_cases he : i=j
      · subst i
        simp
      · simp [he,Ne.symm he]
    · have hb : ∀ j, ¬ Pentagon.Clone (r.attachment x) j := fun j hj => hg ⟨j,hj⟩
      rw [r.classWeight_eq_zero_of_bad hb i,zero_add,r.badWeight_eq_of_bad hb]
  refine ⟨label,added,hAdded₀,hAddedSum,hMass,?_⟩
  let mark (x y : V) := M.wrongBetween x y (label x) (label y)
  let GG := ∑ x, ∑ y, r.goodWeight x*r.goodWeight y*mark x y
  let BG := ∑ x, ∑ y, r.badWeight x*r.goodWeight y*mark x y
  let GB := ∑ x, ∑ y, r.goodWeight x*r.badWeight y*mark x y
  let BB := ∑ x, ∑ y, r.badWeight x*r.badWeight y*mark x y
  have hGG : GG = r.wrongGoodOrderedMass := by
    have hh (i : Fin 5) (x : V) :
        r.classWeight i x*r.conditionalWrongGoodMass i x =
          r.classWeight i x*(∑ y, r.goodWeight y*mark x y) := by
      by_cases hi : Pentagon.Clone (r.attachment x) i
      · rw [r.conditional_good_cross_eq i x]
        apply congrArg (fun z => r.classWeight i x*z)
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : r.IsGood y
        · have he : label x=i := (hGood x ⟨i,hi⟩).trans (r.goodClass_eq_of_clone hi)
          simp only [mark,he,hGood y hy]
        · have hb : ∀ j, ¬ Pentagon.Clone (r.attachment y) j := fun j hj => hy ⟨j,hj⟩
          have hz := r.goodWeight_add_badWeight y
          rw [r.badWeight_eq_of_bad hb,add_eq_right] at hz
          simp only [hz,zero_mul]
      · have hz : r.classWeight i x = 0 := if_neg hi
        simp only [hz,zero_mul]
    calc
      _ = ∑ x, r.goodWeight x*(∑ y, r.goodWeight y*mark x y) := by
        simp only [GG,Finset.mul_sum,mul_assoc]
      _ = ∑ x, ∑ i, r.classWeight i x*(∑ y, r.goodWeight y*mark x y) := by
        simp only [goodWeight,Finset.sum_mul]
      _ = ∑ i, ∑ x, r.classWeight i x*(∑ y, r.goodWeight y*mark x y) := Finset.sum_comm
      _ = _ := by simp only [wrongGoodOrderedMass,hh]
  have hBG : BG ≤ (2/5)*r.badMass*(1-r.badMass) := by
    unfold BG
    simp only [mul_assoc,← Finset.mul_sum]
    have hR (x : V) :
        r.badWeight x*(∑ y, r.goodWeight y*mark x y) ≤ r.badWeight x*((2/5)*(1-r.badMass)) := by
      by_cases hx : r.IsGood x
      · obtain ⟨i,hi⟩ := hx
        simp only [r.badWeight_eq_zero_of_clone hi,zero_mul,le_rfl]
      · apply mul_le_mul_of_nonneg_left _ (r.badWeight_nonneg x)
        have he : (∑ y, r.goodWeight y*mark x y) =
            Pentagon.reassignmentCost r.goodWeight r.goodClass (fun y => asBool (M.color x y)) (assign x) := by
          unfold Pentagon.reassignmentCost
          apply Finset.sum_congr rfl
          intro y _
          by_cases hy : r.IsGood y
          · simp only [mark,hBad x hx,hGood y hy,wrongBetween_eq_reassignment]
          · have hb : ∀ j, ¬ Pentagon.Clone (r.attachment y) j := fun j hj => hy ⟨j,hj⟩
            have hz := r.goodWeight_add_badWeight y
            rw [r.badWeight_eq_of_bad hb,add_eq_right] at hz
            simp only [hz,zero_mul]
        rw [he,← r.goodWeight_sum]
        exact hAssign x
    have hb := Finset.sum_le_sum (s := Finset.univ) fun x (_ : x ∈ (Finset.univ : Finset V)) => hR x
    simp only [← Finset.sum_mul] at hb
    change _ ≤ r.badMass*((2/5)*(1-r.badMass)) at hb
    linarith only [hb]
  have hGB : GB = BG := by
    unfold GB BG
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_comm (r.goodWeight x),show mark x y = mark y x from M.wrongBetween_symm ..]
  have hBB : BB ≤ r.badMass^2 := by
    unfold BB badMass
    rw [pow_two,Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (M.wrongBetween_bounds x y _ _).2
      (mul_nonneg (r.badWeight_nonneg x) (r.badWeight_nonneg y))
  have hSplit : M.wrongCrossMass label = (GG+BG+GB+BB)/2 := by
    unfold wrongCrossMass meanEdge FlagSampling.expect
    simp only [Finset.mul_sum]
    have he (x y : V) : M.vertexMass x*(M.vertexMass y*mark x y) =
        r.goodWeight x*r.goodWeight y*mark x y+r.badWeight x*r.goodWeight y*mark x y+
        r.goodWeight x*r.badWeight y*mark x y+r.badWeight x*r.badWeight y*mark x y := by
      rw [← r.goodWeight_add_badWeight x,← r.goodWeight_add_badWeight y]
      ring
    change (∑ x, ∑ y, M.vertexMass x*(M.vertexMass y*mark x y))/2 = _
    simp only [he,Finset.sum_add_distrib,GG,BG,GB,BB]
  rw [hSplit,hGG,hGB]
  linarith only [hBG,hBB]

#print axioms exists_reassigned_partition

end PentagonRoots

end Jacobson.FiniteModel

import Jacobson.EffectiveSupportFiniteDegree
import Jacobson.FiniteSampler
import Jacobson.PentagonFinite

namespace Jacobson.FiniteModel

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V]

/-- A positive-mass copy of the two complementary five cycles.
The template Boolean value true is realized by a blue edge. -/
structure PentagonRoots (M : FiniteModel V) where
  vertex : Fin 5 → V
  positive : ∀ i, 0 < M.vertexMass (vertex i)
  template : ∀ ⦃i j⦄, i ≠ j → asBool (M.color (vertex i) (vertex j)) = Pentagon.red i j

private noncomputable def pentagonWeight (M : FiniteModel V) (r : Fin 5 → V) : ℝ :=
  (∑ i : Fin 5, ∑ j : Fin 5, if i = j then 0 else M.weight (r i) (r j))/2

/-- The sum of the ten unordered edge weights on a five-tuple. -/
noncomputable def pentagonTupleWeight (M : FiniteModel V) (r : Fin 5 → V) : ℝ :=
  M.pentagonWeight r

private noncomputable def pentagonScore (M : FiniteModel V) (r : Fin 5 → V) : ℝ :=
  M.pentagonWeight r+10*(∑ i, M.totalRowFee (r i))

namespace PentagonRoots

variable {M : FiniteModel V}

theorem injective (r : PentagonRoots M) : Function.Injective r.vertex := by
  intro i j he
  by_contra hij
  obtain ⟨a,b,hab,hai,haj,_,_,ha,_⟩ := Pentagon.distinct_rows_differ_twice i j hij
  apply ha
  rw [← r.template hai.symm, ← r.template haj.symm, he]

noncomputable def weightSum (r : PentagonRoots M) : ℝ := M.pentagonWeight r.vertex

noncomputable def score (r : PentagonRoots M) : ℝ := M.pentagonScore r.vertex

theorem score_eq (r : PentagonRoots M) :
    r.score = r.weightSum+10*(∑ i, M.totalRowFee (r.vertex i)) := rfl

def attachment (r : PentagonRoots M) (x : V) (i : Fin 5) : Bool :=
  asBool (M.color x (r.vertex i))

noncomputable def attachmentRest (r : PentagonRoots M) (x : V) (i : Fin 5) : ℝ :=
  ∑ j, if j = i then 0 else M.weight x (r.vertex j)

noncomputable def replacementDefect (r : PentagonRoots M) (x : V) (i : Fin 5) : ℝ :=
  r.attachmentRest x i-r.attachmentRest (r.vertex i) i+
    10*(M.totalRowFee x-M.totalRowFee (r.vertex i))

def IsMinimum (r : PentagonRoots M) : Prop :=
  ∀ s : PentagonRoots M, r.score ≤ s.score

def NearMinimum (r : PentagonRoots M) (κ : ℝ) : Prop :=
  ∀ s : PentagonRoots M, r.score ≤ s.score+κ

theorem IsMinimum.nearMinimum {r : PentagonRoots M} (h : r.IsMinimum) {κ : ℝ} (hκ : 0 ≤ κ) :
    r.NearMinimum κ := fun s => (h s).trans (le_add_of_nonneg_right hκ)

theorem NearMinimum.tolerance_nonneg {r : PentagonRoots M} {κ : ℝ} (h : r.NearMinimum κ) :
    0 ≤ κ := by linarith only [h r]

theorem exists_minimum (r₀ : PentagonRoots M) : ∃ r : PentagonRoots M, r.IsMinimum := by
  classical
  let valid (u : Fin 5 → V) : Prop := (∀ i, 0 < M.vertexMass (u i)) ∧
    ∀ i j, i ≠ j → asBool (M.color (u i) (u j)) = Pentagon.red i j
  let candidates := Finset.univ.filter valid
  have h₀ : r₀.vertex ∈ candidates := by
    apply Finset.mem_filter.2
    exact ⟨Finset.mem_univ _,r₀.positive,fun _ _ h => r₀.template h⟩
  obtain ⟨r,hr,hm⟩ := Finset.exists_min_image candidates M.pentagonScore ⟨_,h₀⟩
  have hv := (Finset.mem_filter.1 hr).2
  refine ⟨⟨r,hv.1,?_⟩,fun s => hm s.vertex ?_⟩
  · exact hv.2
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,s.positive,fun _ _ h => s.template h⟩

/-- Finite minimization has no attainment issue. The light root and
the minimizing root both use the original positive-mass support. -/
theorem exists_minimum_of_light (r₀ : PentagonRoots M) {center d : ℝ}
    (hLight : r₀.weightSum < 53/1000)
    (hdegree : ∀ x, 0 < M.vertexMass x → |M.totalRowFee x-center| ≤ d) :
    ∃ r : PentagonRoots M, r.IsMinimum ∧ r.weightSum < 53/1000+100*d := by
  obtain ⟨r,hr⟩ := r₀.exists_minimum
  refine ⟨r,hr,?_⟩
  have hpoint (i : Fin 5) : M.totalRowFee (r₀.vertex i) ≤ M.totalRowFee (r.vertex i)+2*d := by
    have hb := (abs_le.mp (hdegree _ (r₀.positive i))).2
    have ha := (abs_le.mp (hdegree _ (r.positive i))).1
    linarith only [ha,hb]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  have hcost := hr r₀
  rw [r.score_eq,r₀.score_eq] at hcost
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hs
  linarith only [hs,hcost,hLight]

/-- A clone in class `i` replaces root `i` and keeps the same template. -/
def replace (r : PentagonRoots M) (i : Fin 5) (x : V) (hx : 0 < M.vertexMass x)
    (hc : Pentagon.Clone (r.attachment x) i) : PentagonRoots M where
  vertex := Function.update r.vertex i x
  positive := fun j => by
    by_cases hj : j = i
    · simpa only [hj,Function.update_self] using hx
    · simpa only [Function.update_of_ne hj] using r.positive j
  template := by
    intro a b hab
    by_cases ha : a = i
    · subst a
      simpa only [attachment,Function.update_self, Function.update_of_ne hab.symm] using hc b hab.symm
    by_cases hb : b = i
    · subst b
      rw [Function.update_self, Function.update_of_ne hab,M.color_symm, Pentagon.red_symmetric a i]
      exact hc a hab
    · simpa only [Function.update_of_ne ha,Function.update_of_ne hb] using r.template hab

theorem replace_attachment_same (r : PentagonRoots M) (i : Fin 5) (x : V) (hx : 0 < M.vertexMass x)
    (hc : Pentagon.Clone (r.attachment x) i) (y : V) {j : Fin 5} (hj : j ≠ i) :
    (r.replace i x hx hc).attachment y j = r.attachment y j := by
  simp only [attachment,replace,Function.update_of_ne hj]

theorem replace_attachment_changed (r : PentagonRoots M) (i : Fin 5) (x : V) (hx : 0 < M.vertexMass x)
    (hc : Pentagon.Clone (r.attachment x) i) (y : V) :
    (r.replace i x hx hc).attachment y i = asBool (M.color y x) := by
  simp only [attachment,replace,Function.update_self]

theorem replace_good_class_unchanged (r : PentagonRoots M) (i : Fin 5) (x : V) (hx : 0 < M.vertexMass x)
    (hc : Pentagon.Clone (r.attachment x) i) (y : V) {a b : Fin 5}
    (ha : Pentagon.Clone (r.attachment y) a)
    (hb : Pentagon.Clone ((r.replace i x hx hc).attachment y) b) : a = b :=
  Pentagon.clone_class_preserved _ _ i a b
    (fun _ hj => (r.replace_attachment_same i x hx hc y hj).symm) ha hb

theorem replace_wrong_cross_bad (r : PentagonRoots M) (i : Fin 5) (x : V) (hx : 0 < M.vertexMass x)
    (hc : Pentagon.Clone (r.attachment x) i) (y : V) {a : Fin 5}
    (ha : Pentagon.Clone (r.attachment y) a) (hi : i ≠ a)
    (hwrong : asBool (M.color y x) ≠ Pentagon.red a i) :
    ∀ b, ¬ Pentagon.Clone ((r.replace i x hx hc).attachment y) b := by
  apply Pentagon.wrong_cross_edge_makes_bad (r.attachment y) _ i a
    (fun _ hj => (r.replace_attachment_same i x hx hc y hj).symm) ha hi
  simpa only [replace_attachment_changed] using hwrong

/-- Replacing one root changes precisely the four incident weights. -/
theorem replace_weight_sub (r : PentagonRoots M) (i : Fin 5) (x : V) (hx : 0 < M.vertexMass x)
    (hc : Pentagon.Clone (r.attachment x) i) :
    (r.replace i x hx hc).weightSum-r.weightSum =
      r.attachmentRest x i-r.attachmentRest (r.vertex i) i := by
  let L := r.replace i x hx hc
  let w (s : PentagonRoots M) (a b : Fin 5) := if a=b then 0 else M.weight (s.vertex a) (s.vertex b)
  let δ (j : Fin 5) := (if j=i then 0 else M.weight x (r.vertex j)) -
    (if j=i then 0 else M.weight (r.vertex i) (r.vertex j))
  have h (a b : Fin 5) : w L a b-w r a b =
      (if a=i then δ b else 0)+(if b=i then δ a else 0) := by
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · subst b
        simp [w,δ]
      · simp [w,L,replace,δ,hb,Ne.symm hb]
    by_cases hb : b=i
    · subst b
      simp only [w,L,replace,ha,Function.update_of_ne ha,Function.update_self,if_false,if_true,zero_add,δ]
      rw [M.weight_symm (r.vertex a) x,M.weight_symm (r.vertex a) (r.vertex i)]
    · by_cases hab : a=b <;> simp [w,L,replace,ha,hb,hab]
  have hsumL : (∑ a : Fin 5, ∑ b : Fin 5, if a=i then δ b else 0) = ∑ b, δ b := by
    have hh (a : Fin 5) : (∑ b : Fin 5, if a=i then δ b else 0) =
        if a=i then ∑ b, δ b else 0 := by by_cases ha : a=i <;> simp [ha]
    simp only [hh,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hsumR : (∑ a : Fin 5, ∑ b : Fin 5, if b=i then δ a else 0) = ∑ a, δ a := by
    rw [Finset.sum_comm]
    exact hsumL
  calc
    _ = (∑ a : Fin 5, ∑ b : Fin 5, (w L a b-w r a b))/2 := by
      simp only [Finset.sum_sub_distrib,sub_div]
      rfl
    _ = ((∑ j, δ j)+(∑ j, δ j))/2 := by
      simp only [h,Finset.sum_add_distrib,hsumL,hsumR]
    _ = _ := by
      simp only [δ,attachmentRest,Finset.sum_sub_distrib]
      ring

private theorem replace_degree_sub (r : PentagonRoots M) (i : Fin 5) (x : V) (hx : 0 < M.vertexMass x)
    (hc : Pentagon.Clone (r.attachment x) i) :
    (∑ j, M.totalRowFee ((r.replace i x hx hc).vertex j))-(∑ j, M.totalRowFee (r.vertex j)) =
      M.totalRowFee x-M.totalRowFee (r.vertex i) := by
  have h (j : Fin 5) : M.totalRowFee ((r.replace i x hx hc).vertex j)-M.totalRowFee (r.vertex j) =
      if j=i then M.totalRowFee x-M.totalRowFee (r.vertex i) else 0 := by
    by_cases hj : j=i
    · subst j
      simp only [replace,Function.update_self,if_true]
    · simp only [replace,Function.update_of_ne hj,hj,if_false,sub_self]
  rw [← Finset.sum_sub_distrib]
  simp only [h,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem replace_score_sub (r : PentagonRoots M) (i : Fin 5) (x : V) (hx : 0 < M.vertexMass x)
    (hc : Pentagon.Clone (r.attachment x) i) :
    (r.replace i x hx hc).score-r.score = r.replacementDefect x i := by
  rw [(r.replace i x hx hc).score_eq,r.score_eq]
  unfold replacementDefect
  linarith only [r.replace_weight_sub i x hx hc,r.replace_degree_sub i x hx hc]

theorem replacementDefect_nonneg {r : PentagonRoots M} (hm : r.IsMinimum)
    (i : Fin 5) (x : V) (hx : 0 < M.vertexMass x) (hc : Pentagon.Clone (r.attachment x) i) :
    0 ≤ r.replacementDefect x i := by
  rw [← r.replace_score_sub i x hx hc]
  exact sub_nonneg.mpr (hm (r.replace i x hx hc))

theorem replacementDefect_add_nonneg {r : PentagonRoots M} {κ : ℝ} (hm : r.NearMinimum κ)
    (i : Fin 5) (x : V) (hx : 0 < M.vertexMass x) (hc : Pentagon.Clone (r.attachment x) i) :
    0 ≤ r.replacementDefect x i+κ := by
  rw [← r.replace_score_sub i x hx hc]
  linarith only [hm (r.replace i x hx hc)]

theorem replace_nearMinimum {r : PentagonRoots M} {κ : ℝ} (hm : r.NearMinimum κ)
    (i : Fin 5) (x : V) (hx : 0 < M.vertexMass x) (hc : Pentagon.Clone (r.attachment x) i) :
    (r.replace i x hx hc).NearMinimum (r.replacementDefect x i+κ) := by
  intro s
  linarith only [hm s,r.replace_score_sub i x hx hc]

/-- The next replacement may use the first replacement's entire
objective excess, and the original minimum still bounds it below. -/
theorem second_replacementDefect_ge {r : PentagonRoots M} (hm : r.IsMinimum)
    (i j : Fin 5) (x y : V) (hx : 0 < M.vertexMass x) (hy : 0 < M.vertexMass y)
    (hc : Pentagon.Clone (r.attachment x) i)
    (hc' : Pentagon.Clone ((r.replace i x hx hc).attachment y) j) :
    -r.replacementDefect x i ≤ (r.replace i x hx hc).replacementDefect y j := by
  let s := r.replace i x hx hc
  have h₁ : s.score-r.score = r.replacementDefect x i := r.replace_score_sub i x hx hc
  have h₂ := s.replace_score_sub j y hy hc'
  have h₃ := hm (s.replace j y hy hc')
  change r.score ≤ (s.replace j y hy hc').score at h₃
  linarith only [h₁,h₂,h₃]

theorem replace_weight_le (r : PentagonRoots M) (i : Fin 5) (x : V) (hx : 0 < M.vertexMass x)
    (hc : Pentagon.Clone (r.attachment x) i) {center d : ℝ}
    (hdegree : ∀ y, 0 < M.vertexMass y → |M.totalRowFee y-center| ≤ d) :
    (r.replace i x hx hc).weightSum ≤ r.weightSum+20*d+r.replacementDefect x i := by
  have h := r.replace_weight_sub i x hx hc
  have hxlow := (abs_le.mp (hdegree x hx)).1
  have hroot := (abs_le.mp (hdegree (r.vertex i) (r.positive i))).2
  unfold replacementDefect
  linarith only [h,hxlow,hroot]

end PentagonRoots

#print axioms PentagonRoots.exists_minimum_of_light
#print axioms PentagonRoots.replace_good_class_unchanged
#print axioms PentagonRoots.replace_wrong_cross_bad
#print axioms PentagonRoots.replace_score_sub
#print axioms PentagonRoots.second_replacementDefect_ge

end Jacobson.FiniteModel


import Jacobson.EffectiveSupportFiniteGeometryBudget

/-! Two internal witnesses and the unique witness for each wrong cross pair. -/
namespace Jacobson.FiniteModel.PentagonRoots

open Finset FlagSampling
open scoped BigOperators

noncomputable section

variable {V : Type} [Fintype V] {M : FiniteModel V}

private theorem asBool_inj' : Function.Injective asBool := by
  intro x y h
  cases x <;> cases y <;> simp_all [asBool]

theorem cover_of_witness (r : PentagonRoots M) (x y : V) (k : Fin 5)
    (hx : r.attachment x k = asBool (M.color x y))
    (hy : r.attachment y k = asBool (M.color x y)) :
    1 ≤ M.weight x y+M.weight x (r.vertex k)+M.weight y (r.vertex k) :=
  M.covers x y (r.vertex k) (asBool_inj' hx.symm) (asBool_inj' hy.symm)

/-- The two distinct roots of the correct color are averaged, so the
expense charged to the endpoints enters with coefficient one half. -/
theorem internal_two_witnesses (r : PentagonRoots M) (x y : V) (i : Fin 5)
    (hx : Pentagon.Clone (r.attachment x) i) (hy : Pentagon.Clone (r.attachment y) i) :
    1-(r.attachmentRest x i+r.attachmentRest y i)/2 ≤ M.weight x y := by
  obtain ⟨k,l,hkl,hki,hli,hk,hl⟩ := Pentagon.internal_witnesses i (asBool (M.color x y))
  have h₁ := r.cover_of_witness x y k ((hx k hki).trans hk) ((hy k hki).trans hk)
  have h₂ := r.cover_of_witness x y l ((hx l hli).trans hl) ((hy l hli).trans hl)
  have hex : i ∉ ({k,l} : Finset (Fin 5)) := by simp [hki.symm,hli.symm]
  have h₃ := r.attachmentRest_ge_sum x i hex
  have h₄ := r.attachmentRest_ge_sum y i hex
  simp only [sum_insert (show k ∉ ({l} : Finset (Fin 5)) by simp [hkl]),sum_singleton] at h₃ h₄
  linarith only [h₁,h₂,h₃,h₄]

def wrongWitness (i j : Fin 5) : Fin 5 :=
  if h : i ≠ j then (Pentagon.wrong_cross_witness_unique i j h).choose else i

theorem wrongWitness_self (i : Fin 5) : wrongWitness i i = i := dif_neg (not_not.mpr rfl)

theorem wrongWitness_specs (i j : Fin 5) (h : i ≠ j) :
    wrongWitness i j ≠ i ∧ wrongWitness i j ≠ j ∧
      Pentagon.red i (wrongWitness i j) = !Pentagon.red i j ∧
      Pentagon.red j (wrongWitness i j) = !Pentagon.red i j := by
  rw [wrongWitness,dif_pos h]
  exact (Pentagon.wrong_cross_witness_unique i j h).choose_spec.1

theorem wrongWitness_symmetric (i j : Fin 5) : wrongWitness i j = wrongWitness j i := by
  by_cases h : i=j
  · subst j; rfl
  · have H := (Pentagon.wrong_cross_witness_unique j i (Ne.symm h)).choose_spec.2
    have hw := wrongWitness_specs i j h
    rw [Pentagon.red_symmetric i j] at hw
    calc
      _ = (Pentagon.wrong_cross_witness_unique j i (Ne.symm h)).choose :=
        H _ ⟨hw.2.1,hw.1,hw.2.2.2,hw.2.2.1⟩
      _ = _ := by
        symm
        unfold wrongWitness
        rw [dif_pos (Ne.symm h)]

theorem wrongWitness_injective (i : Fin 5) : Function.Injective (wrongWitness i) := by
  intro j k e
  by_cases hj : j=i
  · subst j
    by_contra hk
    exact (wrongWitness_specs i k hk).1 (e.symm.trans (wrongWitness_self i))
  · by_cases hk : k=i
    · subst k
      exact ((wrongWitness_specs i j (Ne.symm hj)).1 (e.trans (wrongWitness_self i))).elim
    · have h₁ := wrongWitness_specs i j (Ne.symm hj)
      have h₂ := wrongWitness_specs i k (Ne.symm hk)
      rw [← e] at h₂
      exact Pentagon.wrong_cross_witness_injective i j k (wrongWitness i j) (Ne.symm hj) (Ne.symm hk)
        h₁.1 h₁.2.1 h₂.2.1 h₁.2.2.1 h₁.2.2.2 h₂.2.2.1 h₂.2.2.2

theorem wrong_witness_cover (r : PentagonRoots M) (x y : V) {i j : Fin 5}
    (hij : i ≠ j) (hx : Pentagon.Clone (r.attachment x) i) (hy : Pentagon.Clone (r.attachment y) j)
    (hwrong : asBool (M.color x y) ≠ Pentagon.red i j) :
    1 ≤ M.weight x y+M.weight x (r.vertex (wrongWitness i j))+
      M.weight y (r.vertex (wrongWitness i j)) := by
  have hw := wrongWitness_specs i j hij
  have hcol : (!Pentagon.red i j) = asBool (M.color x y) := by
    cases h₁ : Pentagon.red i j <;> cases h₂ : asBool (M.color x y) <;> simp_all
  exact r.cover_of_witness x y _ ((hx _ hw.1).trans (hw.2.2.1.trans hcol))
    ((hy _ hw.2.1).trans (hw.2.2.2.trans hcol))

def witnessCost (r : PentagonRoots M) (x : V) (i j : Fin 5) : ℝ :=
  if i=j then 0 else M.weight x (r.vertex (wrongWitness i j))

theorem witnessCost_nonneg (r : PentagonRoots M) (x : V) (i j : Fin 5) :
    0 ≤ r.witnessCost x i j := by
  unfold witnessCost
  split
  · norm_num
  · exact M.weight_nonneg _ _

theorem witnessCost_symm (r : PentagonRoots M) (x : V) (i j : Fin 5) :
    r.witnessCost x i j = r.witnessCost x j i := by
  simp only [witnessCost,eq_comm (a := j) (b := i),wrongWitness_symmetric j i]

/-- For a fixed class, each of the four witnesses occurs exactly once. -/
theorem witnessCost_sum (r : PentagonRoots M) (x : V) (i : Fin 5) :
    (∑ j, r.witnessCost x i j) = r.attachmentRest x i := by
  let g := Equiv.ofBijective (wrongWitness i) (Finite.injective_iff_bijective.1 (wrongWitness_injective i))
  have hfix (j : Fin 5) : g j=i ↔ j=i := by
    change wrongWitness i j=i ↔ j=i
    exact ⟨fun h => wrongWitness_injective i (h.trans (wrongWitness_self i).symm),
      fun h => h ▸ wrongWitness_self i⟩
  unfold attachmentRest
  rw [← g.sum_comp (fun j => if j=i then (0:ℝ) else M.weight x (r.vertex j))]
  apply sum_congr rfl
  intro j _
  change (if i=j then 0 else M.weight x (r.vertex (wrongWitness i j))) =
    if g j=i then 0 else M.weight x (r.vertex (g j))
  simp only [hfix,eq_comm (a := i) (b := j)]
  rfl

end

end Jacobson.FiniteModel.PentagonRoots


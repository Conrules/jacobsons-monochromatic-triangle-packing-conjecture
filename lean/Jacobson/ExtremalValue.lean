import Jacobson.KernelCriterion
import Jacobson.FeeClosure
import Jacobson.PentagonFinite

/-! The sharp fractional lower bound is equivalent to one-tenth being the
minimum of the maximum ordered fee on the closure of actual finite fee pairs.
There is an explicit ten-atom model with both ordered fees one-tenth. -/

namespace Jacobson.ExtremalValue

open FiniteModel Finset

abbrev Atom := Fin 5 × Bool

private def templateColor (a b : Atom) : Color :=
  if a.1 = b.1 then (if a.2 = b.2 then .red else .blue)
  else (if Pentagon.red a.1 b.1 then .red else .blue)

private def templateWeight (a b : Atom) : ℝ := if a.1 = b.1 then 1 else 0

private theorem template_cover (x y z : Atom) :
    templateColor x y = templateColor x z → templateColor x y = templateColor y z →
    1 ≤ templateWeight x y + templateWeight x z + templateWeight y z := by
  intro hc hd
  have hw (a b : Atom) : 0 ≤ templateWeight a b := by unfold templateWeight; split <;> norm_num
  by_cases h₁ : x.1 = y.1
  · rw [show templateWeight x y = 1 by simp [templateWeight,h₁]]
    linarith [hw x z, hw y z]
  by_cases h₂ : x.1 = z.1
  · rw [show templateWeight x z = 1 by simp [templateWeight,h₂]]
    linarith [hw x y, hw y z]
  by_cases h₃ : y.1 = z.1
  · rw [show templateWeight y z = 1 by simp [templateWeight,h₃]]
    linarith [hw x y, hw x z]
  have mono (a b : Bool)
      (h : (if a then Color.red else .blue) = (if b then .red else .blue)) : a = b := by
    cases a <;> cases b <;> simp_all
  simp only [templateColor, if_neg h₁, if_neg h₂, if_neg h₃] at hc hd
  exact (Pentagon.template_has_no_monochromatic_triangle _ _ _ h₁ h₃ h₂ ⟨mono _ _ hc,mono _ _ hd⟩).elim

noncomputable def pentagonModel : FiniteModel Atom where
  vertexMass _ := 1/10
  vertexMass_nonneg _ := by norm_num
  vertexMass_total := by norm_num [Atom]
  color := templateColor
  color_symm := by decide
  weight := templateWeight
  weight_symm x y := by simp only [templateWeight, @eq_comm _ y.1 x.1]
  weight_nonneg x y := by dsimp [templateWeight]; split <;> norm_num
  weight_le_one x y := by dsimp [templateWeight]; split <;> norm_num
  covers := template_cover

theorem pentagon_fees (c : Color) : pentagonModel.fee c = 1/10 := by
  have hpoint (x y : Atom) :
      pentagonModel.colorWeight c x y =
        if x.1 = y.1 then (if (if x.2 = y.2 then Color.red else .blue) = c then 1 else 0) else 0 := by
    by_cases h : x.1 = y.1 <;> simp [colorWeight,pentagonModel,templateWeight,templateColor,h]
  have hrow (x : Atom) : pentagonModel.rowFee c x = 1/10 := by
    unfold rowFee FlagSampling.expect
    simp_rw [hpoint]
    change (∑ y : Fin 5 × Bool, (1/10:ℝ)*_) = _
    rw [Fintype.sum_prod_type]
    obtain ⟨i,b⟩ := x
    cases c <;> cases b <;> simp [mul_ite]
  unfold fee FlagSampling.expect
  simp_rw [hrow]
  norm_num [pentagonModel,Atom]

theorem tenth_attainable : ((1/10:ℝ), (1/10:ℝ)) ∈ attainable :=
  ⟨Atom,inferInstance,pentagonModel,Prod.ext (pentagon_fees .red) (pentagon_fees .blue)⟩

def ClosureLower : Prop :=
  ∀ v ∈ closure attainable, (1/10:ℝ) ≤ max v.1 v.2

/-- An exact reduction to genuine same-model finite fees and their limits. -/
theorem fractional_iff_closure : FractionalJacobsonLowerBound ↔ ClosureLower := by
  constructor
  · intro hf
    have hk := KernelCriterion.fractional_iff_kernel.mp hf
    have hsub : attainable ⊆ {v : Variation.Fee | (1/10:ℝ) ≤ max v.1 v.2} := by
      rintro v ⟨A,f,M,rfl⟩
      let _ : MeasurableSpace A := ⊤
      let _ : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
      have h := hk A inferInstance M.seedMeasure M.sampler M.sampler_feasible
      rw [M.sampler_edge_fee false, M.sampler_edge_fee true] at h
      exact h
    exact fun _ hv => closure_minimal hsub (isClosed_le continuous_const
      (continuous_fst.max continuous_snd)) hv
  · intro h
    apply coverJacobsonLower_iff_fractional.mp
    by_contra hh
    obtain ⟨_,M,hr,hb⟩ := FiniteEmbedding.cheap_model_of_not_cover_lower hh
    exact (max_lt hr hb).not_ge (h _ (subset_closure ⟨_,inferInstance,M,rfl⟩))

theorem exists_minimizing_fee :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1/10 ∧ (t,t) ∈ closure attainable ∧
      (∀ v ∈ closure attainable, t ≤ max v.1 v.2) ∧ (FractionalJacobsonLowerBound ↔ t = 1/10) := by
  obtain ⟨t,ht,hmin,_⟩ := exists_balanced_fee_limit
  have hle : t ≤ (1/10:ℝ) := by simpa using hmin _ (subset_closure tenth_attainable)
  refine ⟨t,(closure_attainable_box ht).1.1,hle,ht,hmin,?_⟩
  constructor
  · intro h
    exact le_antisymm hle (by simpa using fractional_iff_closure.mp h _ ht)
  · intro he
    exact fractional_iff_closure.mpr (fun v hv => he ▸ hmin v hv)

end Jacobson.ExtremalValue

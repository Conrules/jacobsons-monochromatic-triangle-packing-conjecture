import Jacobson.CappedLimit

namespace Jacobson

open Set Filter
open scoped Topology

namespace FiniteModel

variable {V : Type} [Fintype V]

private theorem other_injective : Function.Injective other := by
  intro a b h
  cases a <;> cases b <;> simp_all [other]

/-- Exchange both colors on the same weighted model. -/
def swapColors (M : FiniteModel V) : FiniteModel V where
  vertexMass := M.vertexMass
  vertexMass_nonneg := M.vertexMass_nonneg
  vertexMass_total := M.vertexMass_total
  color := fun x y => other (M.color x y)
  color_symm := fun x y => congrArg other (M.color_symm x y)
  weight := M.weight
  weight_symm := M.weight_symm
  weight_nonneg := M.weight_nonneg
  weight_le_one := M.weight_le_one
  covers := fun x y z h₁ h₂ => M.covers x y z (other_injective h₁) (other_injective h₂)

@[simp] theorem swapColors_colorWeight (M : FiniteModel V) (c : Color) (x y : V) :
    M.swapColors.colorWeight c x y = M.colorWeight (other c) x y := by
  cases c <;> cases h : M.color x y <;> simp [swapColors,colorWeight,other,h]

@[simp] theorem swapColors_rowFee (M : FiniteModel V) (c : Color) (x : V) :
    M.swapColors.rowFee c x = M.rowFee (other c) x := by
  unfold rowFee
  apply congrArg (FlagSampling.expect M.vertexMass)
  exact funext fun y => M.swapColors_colorWeight c x y

@[simp] theorem swapColors_fee (M : FiniteModel V) (c : Color) :
    M.swapColors.fee c = M.fee (other c) := by
  unfold fee
  apply congrArg (FlagSampling.expect M.vertexMass)
  exact funext fun x => M.swapColors_rowFee c x

theorem swapColors_stationary {M : FiniteModel V} {q : ℝ}
    (h : StationaryReduction.RowStationary M q) : StationaryReduction.RowStationary M.swapColors (1-q) := by
  intro x hx
  simp only [swapColors_rowFee,swapColors_fee,other,sub_sub_cancel]
  linarith only [h x hx]

theorem swapColors_edgeCapped {M : FiniteModel V} {q : ℝ}
    (h : CappedReduction.EdgeCapped M q) : CappedReduction.EdgeCapped M.swapColors (1-q) := by
  intro x y hx hy
  have he := h x y hx hy
  cases hc : M.color x y <;>
    simp [SwitchOptimization.oldPrice,SwitchOptimization.altPrice,SwitchOptimization.switched,
      swapColors,colorWeight,other,hc] at he ⊢ <;>
    linarith only [he]

end FiniteModel

namespace CappedLimit

open MomentLimit FiniteModel StationaryReduction CappedReduction

/-- Orient the smaller price as the red multiplier at every index.
The two fees still approach the same global floor. -/
theorem balanced_stationary_capped_sequence_oriented :
    ∃ t θ : ℝ, 1/24 ≤ t ∧ t ≤ 1/10 ∧ θ ∈ Icc (0:ℝ) (1/2) ∧
      (∀ v ∈ closure attainable, t ≤ max v.1 v.2) ∧
      (FractionalJacobsonLowerBound ↔ t=1/10) ∧
      ∃ S : ℕ → Example, ∃ price : ℕ → ℝ,
        (∀ n, price n ∈ Ioc (0:ℝ) (1/2) ∧ RowStationary (S n).model (price n) ∧
          EdgeCapped (S n).model (price n)) ∧
        Tendsto (fun n => ((S n).model.bothFees,price n)) atTop (𝓝 ((t,t),θ)) := by
  obtain ⟨t,q,ht₀,ht₁,hq,hfloor,heq,S,p,h,hlim⟩ := balanced_stationary_capped_sequence
  let S' (n : ℕ) : Example :=
    ⟨(S n).V,(S n).finite,if p n ≤ 1/2 then (S n).model else (S n).model.swapColors⟩
  let p' (n : ℕ) := min (p n) (1-p n)
  let θ := min q (1-q)
  have hθ : θ ∈ Icc (0:ℝ) (1/2) := by
    refine ⟨le_min hq.1 (sub_nonneg.mpr hq.2),?_⟩
    by_cases he : q ≤ 1/2
    · exact (min_le_left _ _).trans he
    · exact (min_le_right _ _).trans (by linarith)
  have hS' (n : ℕ) : p' n ∈ Ioc (0:ℝ) (1/2) ∧ RowStationary (S' n).model (p' n) ∧
      EdgeCapped (S' n).model (p' n) := by
    by_cases he : p n ≤ 1/2
    · have hp' : p' n = p n := min_eq_left (by linarith)
      refine ⟨⟨hp' ▸ (h n).1.1,hp' ▸ he⟩,?_⟩
      simpa only [S',if_pos he,hp'] using (h n).2
    · have hp' : p' n = 1-p n := min_eq_right (by linarith)
      refine ⟨⟨hp' ▸ sub_pos.mpr (h n).1.2,hp' ▸ (by linarith : 1-p n ≤ 1/2)⟩,?_⟩
      simpa only [S',if_neg he,hp'] using
        ⟨swapColors_stationary (h n).2.1,swapColors_edgeCapped (h n).2.2⟩
  have hR : Tendsto (fun n => (S n).model.fee .red) atTop (𝓝 t) := hlim.fst_nhds.fst_nhds
  have hB : Tendsto (fun n => (S n).model.fee .blue) atTop (𝓝 t) := hlim.fst_nhds.snd_nhds
  have hRB (c : Color) : Tendsto (fun n => (S' n).model.fee c) atTop (𝓝 t) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.1 hR ε hε,Metric.tendsto_nhds.1 hB ε hε] with n hr hb
    by_cases he : p n ≤ 1/2
    · cases c
      · simpa only [S',if_pos he] using hr
      · simpa only [S',if_pos he] using hb
    · cases c
      · simpa only [S',if_neg he,swapColors_fee,other] using hb
      · simpa only [S',if_neg he,swapColors_fee,other] using hr
  have hp : Tendsto p atTop (𝓝 q) := hlim.snd_nhds
  have hp' : Tendsto p' atTop (𝓝 θ) := hp.min (tendsto_const_nhds.sub hp)
  exact ⟨t,θ,ht₀,ht₁,hθ,hfloor,heq,S',p',hS',((hRB .red).prodMk_nhds (hRB .blue)).prodMk_nhds hp'⟩

#print axioms balanced_stationary_capped_sequence_oriented

end CappedLimit

end Jacobson

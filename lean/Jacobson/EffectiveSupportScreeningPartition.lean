
import Jacobson.EffectiveSupportScreening
import Jacobson.FiniteBlowupTemplate

/-! Translate the screened finite graph's Boolean statistics into the
unordered edges used by the local packing statement. -/
namespace Jacobson.EffectiveSupport.Screening

open Finset FiniteEmbedding
open scoped BigOperators

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem pairAverage_eq_ordered (f : V → V → ℝ) :
    pairAverage f = (∑ x,∑ y,f x y)/(Fintype.card V:ℝ)^2 := by
  unfold pairAverage average
  rw [← sum_div,div_div,sq]

theorem miss_density_eq [Nonempty V] (G : FiniteCover V) (a : ℝ) (cut : V → Bool) :
    pairAverage (miss (selected G a cut)) =
      1-directedCount G a cut/(Fintype.card V:ℝ)^2 := by
  have hp (x y : V) : miss (selected G a cut) x y =
      1-(if selected G a cut x y then (1:ℝ) else 0) := by
    cases h : selected G a cut x y <;> norm_num [miss,flag,h]
  rw [pairAverage_eq_ordered]
  simp only [hp,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,directedCount]
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  field_simp [hn.ne']

omit [DecidableEq V] in
theorem classMass_eq_count (label : V → Fin 5) (i : Fin 5) :
    classMass label i = (((univ : Finset V).filter (fun x => label x=i)).card:ℝ)/Fintype.card V := by
  unfold classMass average flag
  rw [← sum_filter]
  simp

theorem wrong_density_eq (G : FiniteCover V) (label : V → Fin 5) :
    pairAverage (fun x y => flag (label x ≠ label y ∧ (!G.color x y) ≠
      Pentagon.red (label x) (label y)))/2 =
    ((Pentagon.wrongCrossEdges (KernelCriterion.coloring G) label).card:ℝ)/(Fintype.card V:ℝ)^2 := by
  let f (e : Edge V) : ℝ := if e ∈ Pentagon.wrongCrossEdges (KernelCriterion.coloring G) label then 1 else 0
  have he (x y : V) : flag (label x ≠ label y ∧ (!G.color x y) ≠
      Pentagon.red (label x) (label y)) = extend 0 f x y := by
    by_cases h : x=y
    · subst y
      simp [flag,extend]
    · have E := Pentagon.wrongCross_pair_iff (KernelCriterion.coloring G) label x y h
      change pair x y h ∈ _ ↔ label x ≠ label y ∧ KernelCriterion.coloring G (pair x y h) ≠ _ at E
      rw [KernelCriterion.coloring_pair] at E
      simp only [extend,dif_neg h,f,E,flag]
      cases hc : G.color x y <;> cases ht : Pentagon.red (label x) (label y) <;>
        simp [ht,FiniteModel.fromBool,Pentagon.BadModel.templateColor]
  have hf : coverMass f = ((Pentagon.wrongCrossEdges (KernelCriterion.coloring G) label).card:ℝ) := by
    unfold coverMass f
    rw [← sum_filter]
    simp
  rw [pairAverage_eq_ordered]
  simp only [he,ordered_sum,hf,mul_zero,add_zero]
  ring

/-- The partial-graph stability statement used to derive the lower
variance row. The error term counts all missing ordered pairs, including loops. -/
def DensePartialStability : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (adj color : W → W → Bool),
    (∀ u v, adj u v = adj v u) → (∀ v, adj v v = false) →
    (∀ u v, color u v = color v u) →
    NoMonochromaticTriangle adj color →
    pairAverage (miss adj) ≤ 1/5+1/37600 →
    ∃ lab : W → Fin 5, (∀ i, |classMass lab i-1/5| < 53/10000) ∧
      pairAverage (fun u v => flag (lab u ≠ lab v ∧
        color u v ≠ Pentagon.red (lab u) (lab v)))/2 < 505/10000000

theorem screened_partition [Nonempty V] (G : FiniteCover V)
    (stability : DensePartialStability)
    (h : (Fintype.card V:ℝ)⁻¹+offWeightAverage G+2*offDefectAverage G < 1/5+1/37600) :
    ∃ label : V → Fin 5, (∀ i, (((univ : Finset V).filter (fun x => label x=i)).card:ℝ)/
      Fintype.card V ∈ Set.Ioo (1/5-53/10000) (1/5+53/10000)) ∧
      ((Pentagon.wrongCrossEdges (KernelCriterion.coloring G) label).card:ℝ) <
        (505/10000000 : ℝ)*(Fintype.card V:ℝ)^2 := by
  let ε := (1/5+1/37600-((Fintype.card V:ℝ)⁻¹+offWeightAverage G+2*offDefectAverage G))/2
  have hε : 0 < ε := by dsimp [ε]; linarith only [h]
  obtain ⟨a,ha,cut,hD⟩ := exists_dense_selection_normalized G hε
  have hd : pairAverage (miss (selected G a cut)) ≤ 1/5+1/37600 := by
    rw [miss_density_eq]
    dsimp [ε] at hD
    linarith only [h,hD]
  have hmono : NoMonochromaticTriangle (selected G a cut) (fun x y => !G.color x y) := by
    intro x y z hxy hxz hyz hcolor
    have H := no_monochromatic_triangle G ha cut x y z hxy hxz hyz
    have inj : Function.Injective Bool.not := by intro x y he; cases x <;> cases y <;> simp_all
    exact H ⟨inj hcolor.1,inj hcolor.2⟩
  obtain ⟨label,hmass,hwrong⟩ := stability (selected G a cut) (fun x y => !G.color x y)
    (selected_symm G a cut) (selected_loopless G a cut)
    (fun x y => congrArg Bool.not (G.color_symm x y)) hmono hd
  rw [wrong_density_eq] at hwrong
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  refine ⟨label,?_, (div_lt_iff₀ (sq_pos_of_pos hn)).mp hwrong⟩
  intro i
  have H := hmass i
  rw [classMass_eq_count] at H
  exact ⟨by linarith only [(abs_lt.mp H).1],by linarith only [(abs_lt.mp H).2]⟩

end

end Jacobson.EffectiveSupport.Screening


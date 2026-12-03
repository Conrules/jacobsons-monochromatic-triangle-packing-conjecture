
import Jacobson.EffectiveSupportScreeningPartition
import Jacobson.FiniteBlowupOffStatistics
import Jacobson.EffectiveSupportFiniteModelLaws
import Jacobson.EffectiveSupportPartialStability
import Jacobson.PentagonLocalTemplate

/-! The lower variance row follows from screening and high-density
partial-graph stability in the same padded coloring. -/
namespace Jacobson.EffectiveSupport.Screening

open Finset Filter Blowup FiniteModel
open scoped Topology

variable {V : Type} [Fintype V] [DecidableEq V]

theorem variance_ge_of_screening_stability (M : FiniteModel V)
    (stability : DensePartialStability)
    (pack : NearTemplatePacking (53/10000) (505/10000000))
    (hCheap : ∀ c, M.fee c < 1/10)
    (s : Color → ℝ) (hs : ∀ c, s c ∈ Set.Icc (0:ℝ) 1)
    (hPad : ∀ c, (M.pad s hs).fee c = 1/10) :
    (1/75200:ℝ) ≤ (M.pad s hs).weightVariance := by
  let P := M.pad s hs
  by_contra! hvar
  have hwf (x y : V) : P.weight x y = P.colorWeight .red x y+P.colorWeight .blue x y := by
    unfold colorWeight
    cases P.color x y <;> simp
  have hw : pairStat P P.weight = 1/5 := by
    have h (c : Color) : pairStat P (P.colorWeight c) = P.fee c := rfl
    simp only [pairStat,hwf,mul_add,sum_add_distrib]
    change pairStat P (P.colorWeight .red)+pairStat P (P.colorWeight .blue) = _
    rw [h .red,h .blue,hPad .red,hPad .blue]
    norm_num
  let defect (x y : V) : ℝ := P.weight x y*(1-P.weight x y)
  have hv (x y : V) : 0 ≤ defect x y ∧ defect x y ≤ 1 := by
    dsimp [defect]
    refine ⟨mul_nonneg (P.weight_nonneg _ _) (sub_nonneg.mpr (P.weight_le_one _ _)),?_⟩
    calc
      _ ≤ (1:ℝ)*1 := mul_le_mul (P.weight_le_one _ _)
        (by linarith only [P.weight_nonneg x y]) (sub_nonneg.mpr (P.weight_le_one _ _)) zero_le_one
      _ = _ := by norm_num
  have hsym (x y : V) : defect x y = defect y x := by simp [defect,P.weight_symm x y]
  have M₁ := cloneOffStat_tendsto P P.weight P.weight_symm P.weight_nonneg P.weight_le_one
  have M₂ := cloneOffStat_tendsto P defect hsym (fun x y => (hv x y).1) (fun x y => (hv x y).2)
  rw [hw] at M₁
  have hinv : Tendsto (fun D => (count P D:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (count_tendsto P))
  have hL : Tendsto (fun D => (count P D:ℝ)⁻¹+offWeightAverage (cloneCover P D)+
      2*offDefectAverage (cloneCover P D)) atTop (𝓝 (1/5+2*P.weightVariance)) := by
    convert (hinv.add M₁).add (tendsto_const_nhds.mul M₂) using 1
    · funext D
      rfl
    · rw [zero_add]
      rfl
  have hNumber : 1/5+2*P.weightVariance < (1/5+1/37600:ℝ) := by
    change P.weightVariance < (1/75200:ℝ) at hvar
    linarith only [hvar]
  obtain ⟨A,N,hPack⟩ := pack
  have hf : ∃ᶠ D in atTop, ∃ c : Color, ∃ x : Triangle (Copies M D) → ℝ,
      IsFractionalPacking (cloneColoring M D) c x ∧
        (count M D:ℝ)^2/20-A*(count M D:ℝ) ≤ packingMass x := by
    apply Filter.Eventually.frequently
    filter_upwards [hL.eventually_lt_const hNumber,
      (tendsto_atTop.1 (count_tendsto P)) (max 1 N)] with D hc hn
    let : Nonempty (Copies P D) := Fintype.card_pos_iff.mp ((le_max_left 1 N).trans hn)
    obtain ⟨label,hmass,hwrong⟩ := screened_partition (cloneCover P D) stability hc
    obtain ⟨c,x,hx,hMass⟩ := hPack (cloneColoring P D) label ((le_max_right 1 N).trans hn) hmass hwrong
    change IsFractionalPacking (cloneColoring (M.pad s hs) D) c x at hx
    rw [cloneColoring_pad] at hx
    exact ⟨c,x,hx,hMass⟩
  exact (max_lt (hCheap .red) (hCheap .blue)).not_ge (fee_ge_of_frequently_clone_packing M hf)

/-- The padded variance bound uses the same finite coloring before and after
padding. High-density partial stability supplies the partition. -/
theorem variance_ge_of_padded_cheap (M : FiniteModel V)
    (hCheap : ∀ c, M.fee c < 1/10)
    (s : Color → ℝ) (hs : ∀ c, s c ∈ Set.Icc (0:ℝ) 1)
    (hPad : ∀ c, (M.pad s hs).fee c = 1/10) :
    (1/75200:ℝ) ≤ (M.pad s hs).weightVariance :=
  variance_ge_of_screening_stability M EffectiveSupport.partial_stability
    Pentagon.nearTemplatePacking_0053 hCheap s hs hPad

end Jacobson.EffectiveSupport.Screening


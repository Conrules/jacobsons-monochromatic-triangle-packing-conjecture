import Jacobson.FiniteEmbedding
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-! Compactness and equalization for scalar fee pairs. The closure is taken
in ℝ²; each element in an approximating sequence comes from one finite model. -/

namespace Jacobson.FiniteModel

open Set Filter
open scoped Topology

theorem fee_le_one {V : Type*} [Fintype V] (M : FiniteModel V) (c : Color) :
    M.fee c ≤ 1 := by
  have ho : FlagSampling.expect M.vertexMass (fun _ => (1:ℝ)) = 1 := by
    simpa only [FlagSampling.expect, mul_one] using M.vertexMass_total
  refine (FlagSampling.expect_mono M.vertexMass_nonneg (f := M.rowFee c) fun v => ?_).trans ho.le
  refine (FlagSampling.expect_mono M.vertexMass_nonneg (f := M.colorWeight c v) fun w => ?_).trans ho.le
  change (if M.color v w = c then M.weight v w else 0) ≤ 1
  split
  · exact M.weight_le_one v w
  · exact zero_le_one

private noncomputable def unitModel : FiniteModel Unit where
  vertexMass _ := 1
  vertexMass_nonneg _ := zero_le_one
  vertexMass_total := by simp
  color _ _ := .red
  color_symm _ _ := rfl
  weight _ _ := 1/3
  weight_symm _ _ := rfl
  weight_nonneg _ _ := by norm_num
  weight_le_one _ _ := by norm_num
  covers _ _ _ _ _ := by norm_num

theorem closure_attainable_box :
    closure attainable ⊆ (Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1) := by
  apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
  rintro v ⟨A, f, M, rfl⟩
  exact ⟨⟨M.fee_nonneg _, M.fee_le_one _⟩, M.fee_nonneg _, M.fee_le_one _⟩

theorem isCompact_fee_closure : IsCompact (closure attainable) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure closure_attainable_box

private theorem closure_moreBlue {v : Variation.Fee} (hv : v ∈ closure attainable)
    {s : ℝ} (hs : 0 < s) (ht : s < 1) : Variation.moreBlue s v ∈ closure attainable := by
  have maps : MapsTo (Variation.moreBlue s) attainable attainable := by
    rintro w ⟨A, f, M, rfl⟩
    exact ⟨A ⊕ Unit, inferInstance, M.augment .blue s hs.le ht.le, M.augment_blue_fees _ _ _⟩
  apply maps.closure _ hv
  unfold Variation.moreBlue
  fun_prop

private theorem closure_moreRed {v : Variation.Fee} (hv : v ∈ closure attainable)
    {s : ℝ} (hs : 0 < s) (ht : s < 1) : Variation.moreRed s v ∈ closure attainable := by
  have maps : MapsTo (Variation.moreRed s) attainable attainable := by
    rintro w ⟨A, f, M, rfl⟩
    exact ⟨A ⊕ Unit, inferInstance, M.augment .red s hs.le ht.le, M.augment_red_fees _ _ _⟩
  apply maps.closure _ hv
  unfold Variation.moreRed Variation.moreBlue
  fun_prop

/-- The closure of finite-model fee pairs has a true balanced minimizing
pair and a sequence of jointly attainable fee pairs tending to it. -/
theorem exists_balanced_fee_limit :
    ∃ t : ℝ, (t,t) ∈ closure attainable ∧
      (∀ w ∈ closure attainable, t ≤ max w.1 w.2) ∧
      ∃ seq : ℕ → Variation.Fee, (∀ i, seq i ∈ attainable) ∧ Tendsto seq atTop (𝓝 (t,t)) := by
  have hne : (closure attainable).Nonempty :=
    ⟨unitModel.bothFees, subset_closure ⟨Unit, inferInstance, unitModel, rfl⟩⟩
  have hct : Continuous (fun v : Variation.Fee => max v.1 v.2) :=
    continuous_fst.max continuous_snd
  obtain ⟨v, hv, hm⟩ := isCompact_fee_closure.exists_isMinOn hne hct.continuousOn
  have hn := closure_attainable_box hv
  have heq : v.1 = v.2 := Variation.fees_equal_at_minimum ⟨hn.1.1, hn.2.1⟩
    (fun _ hs ht => closure_moreBlue hv hs ht) (fun _ hs ht => closure_moreRed hv hs ht)
    (fun _ hw => hm hw)
  obtain ⟨t,u⟩ := v
  dsimp only at heq
  subst u
  refine ⟨t, hv, fun w hw => ?_, ?_⟩
  · simpa using hm hw
  · exact mem_closure_iff_seq_limit.mp hv

theorem cheap_balanced_fee_limit (h : ¬ CoverJacobsonLowerBound) :
    ∃ t : ℝ, t < 1/10 ∧ (t,t) ∈ closure attainable ∧
      (∀ w ∈ closure attainable, t ≤ max w.1 w.2) ∧
      ∃ seq : ℕ → Variation.Fee, (∀ i, seq i ∈ attainable) ∧ Tendsto seq atTop (𝓝 (t,t)) := by
  obtain ⟨n, M, hr, hb⟩ := FiniteEmbedding.cheap_model_of_not_cover_lower h
  obtain ⟨t, hmem, hmin, hs⟩ := exists_balanced_fee_limit
  have hw : M.bothFees ∈ attainable := ⟨Fin n, inferInstance, M, rfl⟩
  exact ⟨t, (hmin M.bothFees (subset_closure hw)).trans_lt (max_lt hr hb), hmem, hmin, hs⟩

end Jacobson.FiniteModel

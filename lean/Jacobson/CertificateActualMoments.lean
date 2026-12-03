import Jacobson.CertificateSamplePermutation
import Jacobson.CertificateRootedGram

/-! The actual host-conditioned monomial table of one six-vertex draw.
Vertex invariance uses the same permutation of the vertex and edge seeds. -/
namespace Jacobson.Certificate.Sampling

open MeasureTheory Relabeling
open scoped Sym2

variable {Ω : Type*} [MeasurableSpace Ω]

def sampledHost (K : DecoratedSampler Ω) (u : Slot → Ω) : SixHosts :=
  graphOfMask (hostMask K u)

theorem sampledHost_adj (K : DecoratedSampler Ω) (u : Slot → Ω) {i j : SixVertex}
    (hne : i ≠ j) :
    (sampledHost K u).Adj i j ↔ K.color (fullSeed u (position hne).val) = true := by
  change (i ≠ j ∧ (hostMask K u).testBit (edgeBitIndex i j) = true) ↔ _
  rw [← position_val hne,hostMask_testBit K u (position hne).isLt]
  exact and_iff_right hne

private theorem position_symm {i j : SixVertex} (h : i ≠ j) :
    position h = position h.symm := by
  apply Fin.ext
  rw [position_val,position_val,edgeBitIndex_symm]

noncomputable def sampledWeight (K : DecoratedSampler Ω) (u : Slot → Ω) : Sym2 SixVertex → ℝ :=
  Sym2.lift ⟨fun i j => if h : i ≠ j then K.weight (fullSeed u (position h).val) else 0,
    by
      intro i j
      by_cases h : i = j
      · subst j
        rfl
      · dsimp only
        rw [dif_pos (show i ≠ j from h),dif_pos (Ne.symm h),position_symm h]⟩

theorem sampledWeight_mk (K : DecoratedSampler Ω) (u : Slot → Ω) (i j : SixVertex) :
    sampledWeight K u s(i,j) = if h : i ≠ j then K.weight (fullSeed u (position h).val) else 0 :=
  Sym2.lift_mk _ _ _

private theorem ae_symmetric {K : DecoratedSampler Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℝ}
    (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight) :
    ∀ᵐ u ∂(Measure.pi fun _ : Slot => μ), ∀ p : EdgeSlot,
      K.color (fullSeed u p.val) = K.color (EffectiveSupport.Sampling.swapSeed (fullSeed u p.val)) ∧
      K.weight (fullSeed u p.val) = K.weight (EffectiveSupport.Sampling.swapSeed (fullSeed u p.val)) := by
  apply ae_all_iff.mpr
  intro p
  have hi : Function.Injective (feeSlots p) := by
    intro i j hij
    have hj : coordinateMap p (.inr i) = coordinateMap p (.inr j) := hij
    exact Sum.inr.inj ((coordinates_bijective p).1 hj)
  have hp := EffectiveSupport.Sampling.select_coordinates μ (feeSlots p) hi
  exact hp.quasiMeasurePreserving.ae h.symmetric

/-- The entire sample, including repeated powers of any edge weight,
transforms equivariantly under a common permutation of all 21 seeds. -/
theorem sampled_permutation {K : DecoratedSampler Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℝ} (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (g : SixPermutations) :
    ∀ᵐ u ∂(Measure.pi fun _ : Slot => μ),
      relabelHost g (sampledHost K (permuteDraw g u)) = sampledHost K u ∧
      ∀ e : Sym2 SixVertex,
        sampledWeight K (permuteDraw g u) e = sampledWeight K u (Sym2.map g e) := by
  filter_upwards [ae_symmetric h] with u hu
  have hordered (i j : SixVertex) (hij : i < j) :
      let e := position (ne_of_lt hij)
      let e' := position (g.injective.ne (ne_of_lt hij))
      K.color (fullSeed (permuteDraw g u) e.val) = K.color (fullSeed u e'.val) ∧
      K.weight (fullSeed (permuteDraw g u) e.val) = K.weight (fullSeed u e'.val) := by
    dsimp only
    rw [fullSeed_permuted g u hij]
    split
    · exact ⟨rfl,rfl⟩
    · exact ⟨(hu _).1.symm,(hu _).2.symm⟩
  have hp {i j : SixVertex} (hij : i ≠ j) :
      let e := position hij
      let e' := position (g.injective.ne hij)
      K.color (fullSeed (permuteDraw g u) e.val) = K.color (fullSeed u e'.val) ∧
      K.weight (fullSeed (permuteDraw g u) e.val) = K.weight (fullSeed u e'.val) := by
    rcases lt_or_gt_of_ne hij with hl|hl
    · exact hordered i j hl
    · simpa only [← position_symm hij,← position_symm (g.injective.ne hij)] using hordered j i hl
  refine ⟨?_,?_⟩
  · ext i j
    obtain ⟨a,rfl⟩ := g.surjective i
    obtain ⟨b,rfl⟩ := g.surjective j
    change (sampledHost K (permuteDraw g u)).Adj (g.symm (g a)) (g.symm (g b)) ↔ _
    simp only [Equiv.symm_apply_apply]
    by_cases he : a=b
    · subst b
      simp
    rw [sampledHost_adj _ _ he,sampledHost_adj _ _ (g.injective.ne he),(hp he).1]
  · intro e
    induction e using Sym2.inductionOn with
    | _ i j =>
      rw [Sym2.map_mk,sampledWeight_mk,sampledWeight_mk]
      by_cases hij : i=j
      · subst j
        simp
      · rw [dif_pos hij,dif_pos (g.injective.ne hij),(hp hij).2]

private theorem measurable_fullSeed (p : ℕ) : Measurable (fun u : Slot → Ω => fullSeed u p) :=
  (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk (measurable_pi_apply _))

theorem measurable_host_eq (K : DecoratedSampler Ω) (a : SixHosts) :
    MeasurableSet {u : Slot → Ω | sampledHost K u = a} := by
  classical
  have he : {u : Slot → Ω | sampledHost K u = a} =
      ⋂ i : SixVertex, ⋂ j : SixVertex, {u | (sampledHost K u).Adj i j ↔ a.Adj i j} := by
    ext u
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    exact ⟨fun h i j => h ▸ Iff.rfl,fun h => by ext i j; exact h i j⟩
  rw [he]
  refine MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j => ?_))
  by_cases hij : i=j
  · subst j
    simp
  have hC : MeasurableSet {u : Slot → Ω | K.color (fullSeed u (position hij).val) = true} :=
    measurableSet_eq_fun (K.measurable_color.comp (measurable_fullSeed _)) measurable_const
  by_cases h : a.Adj i j
  · simpa only [sampledHost_adj _ _ hij,h,iff_true] using hC
  · simp only [sampledHost_adj _ _ hij,h,iff_false]
    exact hC.compl

private theorem measurable_weight (K : DecoratedSampler Ω) (e : Sym2 SixVertex) :
    Measurable (fun u : Slot → Ω => sampledWeight K u e) := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    by_cases h : i=j
    · subst j
      simp [sampledWeight_mk]
    · simp only [sampledWeight_mk,dif_pos (show i ≠ j from h)]
      exact K.measurable_weight.comp (measurable_fullSeed (position h).val)

theorem sampledWeight_box (K : DecoratedSampler Ω) (u : Slot → Ω) (e : Sym2 SixVertex) :
    sampledWeight K u e ∈ Set.Icc (0:ℝ) 1 := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [sampledWeight_mk]
    split
    · exact K.bounded_weight _
    · exact ⟨le_rfl,zero_le_one⟩

noncomputable def onHost (K : DecoratedSampler Ω) (a : SixHosts) (m : List (Sym2 SixVertex))
    (u : Slot → Ω) : ℝ := by
  classical
  exact if sampledHost K u = a then (m.map (sampledWeight K u)).prod else 0

private theorem monomial_box (K : DecoratedSampler Ω) (u : Slot → Ω) (m : List (Sym2 SixVertex)) :
    (m.map (sampledWeight K u)).prod ∈ Set.Icc (0:ℝ) 1 := by
  induction m with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | cons e m ih =>
    have h := sampledWeight_box K u e
    exact ⟨mul_nonneg h.1 ih.1,by simpa using (mul_le_mul h.2 ih.2 ih.1 zero_le_one)⟩

private theorem onHost_bound (K : DecoratedSampler Ω) (a : SixHosts) (m : List (Sym2 SixVertex))
    (u : Slot → Ω) : 0 ≤ onHost K a m u ∧ onHost K a m u ≤ onHost K a [] u := by
  unfold onHost
  split
  · exact monomial_box K u m
  · norm_num

theorem onHost_measurable (K : DecoratedSampler Ω) (a : SixHosts) (m : List (Sym2 SixVertex)) :
    Measurable (onHost K a m) := by
  have hm : Measurable (fun u => (m.map (sampledWeight K u)).prod) := by
    induction m with
    | nil => exact measurable_const
    | cons e m ih => exact (measurable_weight K e).mul ih
  exact Measurable.ite (measurable_host_eq K a) hm measurable_const

theorem onHost_integrable (K : DecoratedSampler Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : SixHosts) (m : List (Sym2 SixVertex)) :
    Integrable (onHost K a m) (Measure.pi fun _ : Slot => μ) := by
  refine Integrable.of_bound (onHost_measurable K a m).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (onHost_bound K a m u).1]
  refine (onHost_bound K a m u).2.trans ?_
  unfold onHost
  split <;> norm_num

noncomputable def actualMoment (K : DecoratedSampler Ω) (μ : Measure Ω)
    (a : SixHosts) (m : List (Sym2 SixVertex)) : ℝ :=
  ∫ u, onHost K a m u ∂(Measure.pi fun _ : Slot => μ)

theorem actualMoment_box (K : DecoratedSampler Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : SixHosts) (m : List (Sym2 SixVertex)) :
    0 ≤ actualMoment K μ a m ∧ actualMoment K μ a m ≤ actualMoment K μ a [] :=
  ⟨integral_nonneg (fun u => (onHost_bound K a m u).1),
    integral_mono (onHost_integrable K μ a m) (onHost_integrable K μ a [])
      (fun u => (onHost_bound K a m u).2)⟩

theorem actualMoment_perm (K : DecoratedSampler Ω) (μ : Measure Ω)
    (a : SixHosts) {m n : List (Sym2 SixVertex)} (hp : m.Perm n) :
    actualMoment K μ a m = actualMoment K μ a n := by
  unfold actualMoment
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun u => by
    unfold onHost
    split
    · exact (hp.map (sampledWeight K u)).prod_eq
    · rfl)

theorem actualMoment_equivariant {K : DecoratedSampler Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℝ} (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (g : SixPermutations) (a : SixHosts) (m : List (Sym2 SixVertex)) :
    actualMoment K μ (relabelHost g a) (m.map (Sym2.map g)) = actualMoment K μ a m := by
  unfold actualMoment
  rw [← (permuteDraw_preserving g μ).integral_comp' (onHost K a m)]
  apply integral_congr_ae
  filter_upwards [sampled_permutation h g] with u hu
  unfold onHost
  rw [← hu.1]
  have ih : relabelHost g (sampledHost K (permuteDraw g u)) = relabelHost g a ↔
      sampledHost K (permuteDraw g u) = a := by
    constructor
    · intro hh
      ext i j
      have he := congrArg (fun G : SixHosts => G.Adj (g i) (g j)) hh
      change (sampledHost K (permuteDraw g u)).Adj (g.symm (g i)) (g.symm (g j)) =
        a.Adj (g.symm (g i)) (g.symm (g j)) at he
      exact iff_of_eq (by simpa only [Equiv.symm_apply_apply] using he)
    · intro hh
      exact congrArg (relabelHost g) hh
  rw [show (relabelHost g (sampledHost K (permuteDraw g u)) = relabelHost g a) =
    (sampledHost K (permuteDraw g u) = a) from propext ih]
  simp only [List.map_map,Function.comp_def,← hu.2]

end Jacobson.Certificate.Sampling

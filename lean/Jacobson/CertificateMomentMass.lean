import Jacobson.CertificateActualMoments

/-! Nonzero mass and the common box inequalities for the actual moments,
with color symmetrization performed on an already sampled model. -/
namespace Jacobson.Certificate.Sampling

open MeasureTheory Relabeling
open scoped Sym2

noncomputable local instance sampledFintype : Fintype SixHosts := Fintype.ofFinite _

variable {Ω : Type*} [MeasurableSpace Ω]

theorem actualMoment_mass (K : DecoratedSampler Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∑ a : SixHosts, actualMoment K μ a []) = 1 := by
  classical
  unfold actualMoment
  rw [← integral_finsetSum _ (fun a _ => onHost_integrable K μ a [])]
  have h (u : Slot → Ω) : (∑ a : SixHosts, onHost K a [] u) = 1 := by
    simp [onHost]
  simp_rw [h]
  simp

theorem exists_positive_host (K : DecoratedSampler Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ a : SixHosts, 0 < actualMoment K μ a [] := by
  by_contra! h
  have hs := Finset.sum_nonpos (s := (Finset.univ : Finset SixHosts)) (fun a _ => h a)
  rw [actualMoment_mass K μ] at hs
  norm_num at hs

noncomputable def symmetricMoment (K : DecoratedSampler Ω) (μ : Measure Ω) :
    SixHosts → List (Sym2 SixVertex) → ℝ :=
  colorAverage (actualMoment K μ)

theorem symmetricMoment_complement (K : DecoratedSampler Ω) (μ : Measure Ω)
    (a : SixHosts) (m : List (Sym2 SixVertex)) :
    symmetricMoment K μ aᶜ m = symmetricMoment K μ a m :=
  colorAverage_complement (actualMoment K μ) a m

theorem symmetricMoment_box (K : DecoratedSampler Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : SixHosts) (m : List (Sym2 SixVertex)) :
    0 ≤ symmetricMoment K μ a m ∧ symmetricMoment K μ a m ≤ symmetricMoment K μ a [] := by
  unfold symmetricMoment colorAverage
  exact ⟨by linarith [(actualMoment_box K μ a m).1,(actualMoment_box K μ aᶜ m).1],
    by linarith [(actualMoment_box K μ a m).2,(actualMoment_box K μ aᶜ m).2]⟩

theorem symmetricMoment_perm (K : DecoratedSampler Ω) (μ : Measure Ω)
    (a : SixHosts) {m n : List (Sym2 SixVertex)} (hp : m.Perm n) :
    symmetricMoment K μ a m = symmetricMoment K μ a n := by
  simp only [symmetricMoment,colorAverage,actualMoment_perm K μ _ hp]

theorem symmetricMoment_equivariant {K : DecoratedSampler Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℝ} (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (g : SixPermutations) (a : SixHosts) (m : List (Sym2 SixVertex)) :
    symmetricMoment K μ (relabelHost g a) (m.map (Sym2.map g)) = symmetricMoment K μ a m := by
  simp only [symmetricMoment,colorAverage,← relabelHost_complement,actualMoment_equivariant h]

theorem exists_positive_symmetric_host (K : DecoratedSampler Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ a : SixHosts, 0 < symmetricMoment K μ a [] := by
  obtain ⟨a,ha⟩ := exists_positive_host K μ
  exact ⟨a,by unfold symmetricMoment colorAverage; linarith [(actualMoment_box K μ aᶜ []).1]⟩

/-- Coverage up to vertex relabeling and color exchange suffices for strict
positive total mass on any nonduplicated or duplicated representative list. -/
theorem representative_mass_pos {K : DecoratedSampler Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℝ} (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    {A : Type*} (catalogue : List A) (representative : A → SixHosts)
    (cover : ∀ a : SixHosts, ∃ b ∈ catalogue, ∃ g : SixPermutations,
      a = relabelHost g (representative b) ∨ a = relabelHost g (representative b)ᶜ) :
    0 < (catalogue.map (fun b => symmetricMoment K μ (representative b) [])).sum := by
  obtain ⟨a,ha⟩ := exists_positive_symmetric_host K μ
  obtain ⟨b,hb,g,(hb'|hb')⟩ := cover a
  all_goals
    have he (a' : SixHosts) := symmetricMoment_equivariant h g a' []
    simp only [List.map_nil] at he
    have hh : 0 < symmetricMoment K μ (representative b) [] := by
      simpa only [hb',he,symmetricMoment_complement] using ha
    refine hh.trans_le (List.single_le_sum (fun r hr => ?_) _ (List.mem_map_of_mem hb))
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    exact (symmetricMoment_box K μ _ _).1

end Jacobson.Certificate.Sampling

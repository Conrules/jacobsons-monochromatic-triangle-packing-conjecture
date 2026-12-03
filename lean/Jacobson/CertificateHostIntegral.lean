import Jacobson.CertificateMomentMass

/-! Passing from the sample of a labelled host to expectations on an
isomorphism class, with the exact size of the orbit. -/
namespace Jacobson.Certificate.Sampling

open MeasureTheory Relabeling
open scoped BigOperators Sym2

noncomputable local instance hostType : Fintype SixHosts := Fintype.ofFinite _
noncomputable local instance classType :
    Fintype (MulAction.orbitRel.Quotient SixPermutations SixHosts) := Fintype.ofFinite _
noncomputable local instance orbitType (a : SixHosts) :
    Fintype (MulAction.orbit SixPermutations a) := Fintype.ofFinite _

noncomputable def orbitCard (a : SixHosts) : ℕ :=
  Fintype.card (MulAction.orbit SixPermutations a)

theorem orbitCard_pos (a : SixHosts) : 0 < orbitCard a := by
  let _ : Nonempty (MulAction.orbit SixPermutations a) := ⟨⟨a,MulAction.mem_orbit_self a⟩⟩
  exact Fintype.card_pos

theorem orbitCard_relabel (g : SixPermutations) (a : SixHosts) :
    orbitCard (relabelHost g a) = orbitCard a := by
  have h : MulAction.orbit SixPermutations (relabelHost g a) =
      MulAction.orbit SixPermutations a := MulAction.orbit_smul g a
  exact Fintype.card_congr (Equiv.setCongr h)

theorem orbitCard_compl (a : SixHosts) : orbitCard aᶜ = orbitCard a := by
  apply Fintype.card_congr
  exact ({
    toFun := fun b => ⟨b.valᶜ,by
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp b.property
      exact MulAction.mem_orbit_iff.mpr ⟨g,by
        change relabelHost g a = b.val
          at hg
        change relabelHost g aᶜ = b.valᶜ
        rw [relabelHost_complement,hg]⟩⟩
    invFun := fun b => ⟨b.valᶜ,by
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp b.property
      exact MulAction.mem_orbit_iff.mpr ⟨g,by
        change relabelHost g aᶜ = b.val at hg
        rw [relabelHost_complement] at hg
        change relabelHost g a = b.valᶜ
        simpa using congrArg (fun h : SixHosts => hᶜ) hg⟩⟩
    left_inv := fun _ => Subtype.ext (compl_compl _)
    right_inv := fun _ => Subtype.ext (compl_compl _)
  } : MulAction.orbit SixPermutations a ≃ MulAction.orbit SixPermutations aᶜ).symm

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def classMoment (K : DecoratedSampler Ω) (μ : Measure Ω)
    (a : SixHosts) (m : List (Sym2 SixVertex)) : ℝ :=
  (orbitCard a:ℝ)*symmetricMoment K μ a m

theorem classMoment_box (K : DecoratedSampler Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : SixHosts) (m : List (Sym2 SixVertex)) :
    0 ≤ classMoment K μ a m ∧ classMoment K μ a m ≤ classMoment K μ a [] :=
  ⟨mul_nonneg (Nat.cast_nonneg _) (symmetricMoment_box K μ a m).1,
    mul_le_mul_of_nonneg_left (symmetricMoment_box K μ a m).2 (Nat.cast_nonneg _)⟩

theorem classMoment_equivariant {K : DecoratedSampler Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℝ} (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (g : SixPermutations) (a : SixHosts) (m : List (Sym2 SixVertex)) :
    classMoment K μ (relabelHost g a) (m.map (Sym2.map g)) = classMoment K μ a m := by
  simp only [classMoment,orbitCard_relabel,symmetricMoment_equivariant h]

theorem classMoment_compl (K : DecoratedSampler Ω) (μ : Measure Ω)
    (a : SixHosts) (m : List (Sym2 SixVertex)) :
    classMoment K μ aᶜ m = classMoment K μ a m := by
  simp only [classMoment,orbitCard_compl,symmetricMoment_complement]

theorem classMoment_perm (K : DecoratedSampler Ω) (μ : Measure Ω)
    (a : SixHosts) {m n : List (Sym2 SixVertex)} (h : m.Perm n) :
    classMoment K μ a m = classMoment K μ a n := by
  simp only [classMoment,symmetricMoment_perm K μ a h]

theorem classMoment_mass_pos {K : DecoratedSampler Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℝ} (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    {A : Type*} (catalogue : List A) (representative : A → SixHosts)
    (cover : ∀ a : SixHosts, ∃ b ∈ catalogue, ∃ g : SixPermutations,
      a = relabelHost g (representative b) ∨ a = relabelHost g (representative b)ᶜ) :
    0 < (catalogue.map (fun b => classMoment K μ (representative b) [])).sum := by
  obtain ⟨a,ha⟩ := exists_positive_symmetric_host K μ
  have hapos : 0 < classMoment K μ a [] := mul_pos (by exact_mod_cast orbitCard_pos a) ha
  obtain ⟨b,hb,g,(hb'|hb')⟩ := cover a
  all_goals
    have he (a' : SixHosts) := classMoment_equivariant h g a' []
    simp only [List.map_nil] at he
    have hh : 0 < classMoment K μ (representative b) [] := by
      simpa only [hb',he,classMoment_compl] using hapos
    refine hh.trans_le (List.single_le_sum (fun r hr => ?_) _ (List.mem_map_of_mem hb))
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    exact (classMoment_box K μ _ _).1

noncomputable def onHostScore (K : DecoratedSampler Ω) (a : SixHosts)
    (test : (Slot→Ω) → ℝ) (u : Slot→Ω) : ℝ := by
  classical
  exact if sampledHost K u = a then test u else 0

noncomputable def scoreIntegral (K : DecoratedSampler Ω) (μ : Measure Ω) (a : SixHosts)
    (test : (Slot→Ω) → ℝ) : ℝ :=
  ∫ u, onHostScore K a test u ∂(Measure.pi fun _ : Slot => μ)

/-- When the vertex names are changed, the same change of variables is
made in all six root and fifteen edge coordinates. -/
theorem relabel_scoreIntegral {K : DecoratedSampler Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℝ} (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (g : SixPermutations) (a : SixHosts) (test : (Slot→Ω) → ℝ) :
    scoreIntegral K μ a (fun u => test (permuteDraw g u)) =
      scoreIntegral K μ (relabelHost g⁻¹ a) test := by
  unfold scoreIntegral
  rw [← (permuteDraw_preserving g μ).integral_comp' (onHostScore K (relabelHost g⁻¹ a) test)]
  apply integral_congr_ae
  filter_upwards [sampled_permutation h g] with u hu
  have he : sampledHost K u = a ↔ sampledHost K (permuteDraw g u) = relabelHost g⁻¹ a := by
    rw [← hu.1]
    change g • sampledHost K (permuteDraw g u) = a ↔ sampledHost K (permuteDraw g u) = g⁻¹ • a
    exact eq_inv_smul_iff.symm
  unfold onHostScore
  rw [show (sampledHost K u = a) = _ from propext he]

private theorem onHostScore_integrable {K : DecoratedSampler Ω} {μ : Measure Ω}
    (a : SixHosts) {test : (Slot→Ω) → ℝ}
    (ht : Integrable test (Measure.pi fun _ : Slot => μ)) :
    Integrable (onHostScore K a test) (Measure.pi fun _ : Slot => μ) := by
  classical
  unfold onHostScore
  exact ht.indicator (measurable_host_eq K a)

theorem sum_scoreIntegral {K : DecoratedSampler Ω} {μ : Measure Ω} {test : (Slot→Ω) → ℝ}
    (ht : Integrable test (Measure.pi fun _ : Slot => μ)) :
    (∑ a : SixHosts, scoreIntegral K μ a test) = ∫ u, test u ∂(Measure.pi fun _ : Slot => μ) := by
  classical
  unfold scoreIntegral
  rw [← integral_finsetSum _ (fun a _ => onHostScore_integrable a ht)]
  have he (u : Slot → Ω) : (∑ a : SixHosts, onHostScore K a test u) = test u := by
    simp [onHostScore]
  simp_rw [he]

/-- A root row expanded over all 720 labelings of each representative
has expectation 720 times the single labelled root row. -/
theorem relabelled_score_sum {K : DecoratedSampler Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℝ} (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (rep : MulAction.orbitRel.Quotient SixPermutations SixHosts → SixHosts)
    (valid : Function.LeftInverse Quotient.mk'' rep)
    (test : (Slot→Ω) → ℝ) (ht : Integrable test (Measure.pi fun _ : Slot => μ)) :
    (∑ a, (orbitCard (rep a):ℝ)* ∑ g : SixPermutations,
      scoreIntegral K μ (rep a) (fun u => test (permuteDraw g u))) =
      (720:ℝ)*∫ u, test u ∂(Measure.pi fun _ : Slot => μ) := by
  simp_rw [relabel_scoreIntegral h]
  have changeInv (a : MulAction.orbitRel.Quotient SixPermutations SixHosts) :
      (∑ g : SixPermutations, scoreIntegral K μ (relabelHost g⁻¹ (rep a)) test) =
      ∑ g : SixPermutations, scoreIntegral K μ (relabelHost g (rep a)) test :=
    Equiv.sum_comp (Equiv.inv SixPermutations) (fun g => scoreIntegral K μ (relabelHost g (rep a)) test)
  simp_rw [changeInv]
  let f (a : SixHosts) (_ : Unit) := scoreIntegral K μ a test
  have inv (_ : SixPermutations) (_ : SixHosts) (_ : Unit) : (1:ℝ) = 1 := rfl
  have H := relabeled_catalog_sum (G := SixPermutations) rep valid f (fun _ _ => 1) inv
  simp only [Fintype.sum_unique,mul_one,f,six_vertex_permutations,Nat.cast_ofNat,
    sixHost_smul] at H
  rw [sum_scoreIntegral ht] at H
  exact H

end Jacobson.Certificate.Sampling

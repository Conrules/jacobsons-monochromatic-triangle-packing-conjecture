import Jacobson.CertificateSampling
import Jacobson.CertificateTransportSemantics
import Jacobson.EffectiveSupportSampler

/-! The independently sampled vertex and edge slots carry the
permutation of the six labelled vertices. -/
namespace Jacobson.Certificate.Sampling

open MeasureTheory Relabeling
open scoped Sym2

abbrev SixVertex := Fin 6
abbrev OffDiagonalEdge := {e : Sym2 SixVertex // ¬ e.IsDiag}

private theorem edgeCatalog_nondiagonal (p : EdgeSlot) : ¬(edgeAt p.val).IsDiag := by
  revert p
  decide

private def edgeCatalog (p : EdgeSlot) : OffDiagonalEdge := ⟨edgeAt p.val,edgeCatalog_nondiagonal p⟩

private theorem edgeCatalog_bijective : Function.Bijective edgeCatalog := by decide

noncomputable def edgeCatalogEquiv : EdgeSlot ≃ OffDiagonalEdge :=
  Equiv.ofBijective edgeCatalog edgeCatalog_bijective

private def asOffDiagonal {i j : SixVertex} (hne : i ≠ j) : OffDiagonalEdge :=
  ⟨s(i,j),fun h => hne (Sym2.mk_isDiag_iff.mp h)⟩

noncomputable def position {i j : SixVertex} (hne : i ≠ j) : EdgeSlot :=
  edgeCatalogEquiv.symm (asOffDiagonal hne)

private theorem position_check :
    ∀ i j : SixVertex, i ≠ j → edgeBitIndex i j < 15 ∧ edgeAt (edgeBitIndex i j) = s(i,j) := by decide

theorem position_val {i j : SixVertex} (hne : i ≠ j) :
    (position hne).val = edgeBitIndex i j := by
  obtain ⟨hle,he⟩ := position_check i j hne
  have eq : edgeCatalogEquiv ⟨edgeBitIndex i j,hle⟩ = asOffDiagonal hne := Subtype.ext he
  exact congrArg Fin.val (edgeCatalogEquiv.symm_apply_eq.mpr eq.symm)

private theorem edgeSlots_consistent :
    ∀ i j : SixVertex, i < j →
      firstVertex (edgeBitIndex i j) = i.castAdd 15 ∧ secondVertex (edgeBitIndex i j) = j.castAdd 15 := by
  decide

theorem position_sorted {i j : SixVertex} (hij : i ≠ j) :
    firstVertex (position hij).val = (min i j).castAdd 15 ∧
      secondVertex (position hij).val = (max i j).castAdd 15 := by
  rw [position_val]
  rcases lt_or_gt_of_ne hij with h|h
  · simpa [min_eq_left h.le,max_eq_right h.le] using edgeSlots_consistent i j h
  · rw [edgeBitIndex_symm]
    simpa [min_eq_right h.le,max_eq_left h.le] using edgeSlots_consistent j i h

/-- Every certificate edge index refers to one distinct unordered pair. -/
theorem position_exists (p : EdgeSlot) : ∃ i j : SixVertex, ∃ h : i ≠ j,
    edgeAt p.val = s(i,j) ∧ position h = p := by
  have he : ∃ i j : SixVertex, edgeAt p.val = s(i,j) := by
    induction edgeAt p.val using Sym2.inductionOn with
    | _ i j => exact ⟨i,j,rfl⟩
  obtain ⟨i,j,he⟩ := he
  have h : i ≠ j := by
    intro h'
    exact edgeCatalog_nondiagonal p (he ▸ Sym2.mk_isDiag_iff.mpr h')
  have heq : edgeCatalogEquiv p = asOffDiagonal h := Subtype.ext he
  exact ⟨i,j,h,he,edgeCatalogEquiv.symm_apply_eq.mpr heq.symm⟩

theorem edgeNoise_eq_natAdd (p : EdgeSlot) : edgeNoise p.val = p.natAdd 6 := by
  revert p
  decide

private def edgeEquiv (g : SixPermutations) : OffDiagonalEdge ≃ OffDiagonalEdge where
  toFun e := ⟨Sym2.map g e.val,fun h => e.property (Sym2.isDiag_map g.injective |>.mp h)⟩
  invFun e := ⟨Sym2.map g.symm e.val,fun h => e.property (Sym2.isDiag_map g.symm.injective |>.mp h)⟩
  left_inv e := by
    apply Subtype.ext
    change Sym2.map g.symm (Sym2.map g e.val) = e.val
    induction e.val using Sym2.inductionOn with
    | _ x y => simp
  right_inv e := by
    apply Subtype.ext
    change Sym2.map g (Sym2.map g.symm e.val) = e.val
    induction e.val using Sym2.inductionOn with
    | _ x y => simp

noncomputable def edgePerm (g : SixPermutations) : EdgeSlot ≃ EdgeSlot :=
  edgeCatalogEquiv.trans ((edgeEquiv g).trans edgeCatalogEquiv.symm)

theorem edgePerm_position (g : SixPermutations) {i j : SixVertex} (hij : i ≠ j) :
    edgePerm g (position hij) = position (g.injective.ne hij) := by
  unfold edgePerm position
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

noncomputable def slotPerm (g : SixPermutations) : Slot ≃ Slot :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr g (edgePerm g)).trans finSumFinEquiv)

theorem slotPerm_vertex (g : SixPermutations) (i : SixVertex) :
    slotPerm g (i.castAdd 15) = (g i).castAdd 15 := by
  change slotPerm g ((@finSumFinEquiv 6 15) (Sum.inl i)) = (@finSumFinEquiv 6 15) (Sum.inl (g i))
  simp [slotPerm]

theorem slotPerm_noise (g : SixPermutations) (p : EdgeSlot) :
    slotPerm g (edgeNoise p.val) = edgeNoise (edgePerm g p).val := by
  rw [edgeNoise_eq_natAdd,edgeNoise_eq_natAdd]
  change slotPerm g ((@finSumFinEquiv 6 15) (Sum.inr p)) = (@finSumFinEquiv 6 15) (Sum.inr (edgePerm g p))
  simp [slotPerm]

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def permuteDraw (g : SixPermutations) : (Slot → Ω) ≃ᵐ (Slot → Ω) :=
  (MeasurableEquiv.piCongrLeft (fun _ => Ω) (slotPerm g)).symm

theorem permuteDraw_apply (g : SixPermutations) (u : Slot → Ω) (i : Slot) :
    permuteDraw g u i = u (slotPerm g i) := rfl

theorem permuteDraw_preserving (g : SixPermutations) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    MeasurePreserving (permuteDraw g)
      (Measure.pi fun _ : Slot => μ) (Measure.pi fun _ : Slot => μ) :=
  (measurePreserving_piCongrLeft (α := fun _ => Ω) (fun _ => μ) (slotPerm g)).symm

theorem fullSeed_permuted (g : SixPermutations) (u : Slot → Ω)
    {i j : SixVertex} (hij : i < j) :
    fullSeed (permuteDraw g u) (position (ne_of_lt hij)).val =
      if g i ≤ g j then fullSeed u (position (g.injective.ne (ne_of_lt hij))).val
      else EffectiveSupport.Sampling.swapSeed
        (fullSeed u (position (g.injective.ne (ne_of_lt hij))).val) := by
  obtain ⟨hi,hj⟩ := position_sorted (ne_of_lt hij)
  obtain ⟨hi',hj'⟩ := position_sorted (g.injective.ne (ne_of_lt hij))
  rw [min_eq_left hij.le] at hi
  rw [max_eq_right hij.le] at hj
  have hn := slotPerm_noise g (position (ne_of_lt hij))
  rw [edgePerm_position] at hn
  unfold fullSeed EffectiveSupport.Sampling.swapSeed
  simp only [permuteDraw_apply,hi,hj,hi',hj',hn,slotPerm_vertex]
  by_cases h : g i ≤ g j
  · simp only [h,if_true,min_eq_left h,max_eq_right h]
  · have h' := le_of_not_ge h
    simp only [h,if_false,min_eq_right h',max_eq_left h']

end Jacobson.Certificate.Sampling

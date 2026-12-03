import Jacobson.CertificateHostIntegral
import Jacobson.CertificateMaskFeasible

/-! Interpret a raw sparse polynomial as an integral restricted to its
host. This proves the continuous box and triangle-cover semantics. -/
namespace Jacobson.Certificate.Sampling

open MeasureTheory Relabeling Local Flags
open scoped Sym2
variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def coordinateWeight (K : DecoratedSampler Ω) (u : Slot → Ω) (e : ℕ) : ℝ :=
  sampledWeight K u (edgeAt e)

theorem coordinateWeight_valid (K : DecoratedSampler Ω) (u : Slot → Ω) {e : ℕ}
    (h : e < 15) : coordinateWeight K u e = K.weight (fullSeed u e) := by
  obtain ⟨i,j,hd,he,hp⟩ := position_exists ⟨e,h⟩
  unfold coordinateWeight
  change edgeAt e = _ at he
  rw [he,sampledWeight_mk,dif_pos hd,hp]

private theorem onHost_monomial (K : DecoratedSampler Ω) (a : SixHosts) (m : Monomial) (u : Slot → Ω) :
    onHostScore K a (fun v => monomialValue (coordinateWeight K v) m) u =
      onHost K a (m.map edgeAt) u := by
  simp only [onHostScore,onHost,monomialValue,List.map_map,Function.comp_def]
  rfl

theorem onHostPolynomial_integrable
    (K : DecoratedSampler Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : SixHosts) (p : SparsePolynomial) :
    Integrable (onHostScore K a (fun u => polynomialValue (coordinateWeight K u) p))
      (Measure.pi fun _ : Slot => μ) := by
  classical
  induction p with
  | nil =>
    have h : onHostScore K a (fun u => polynomialValue (coordinateWeight K u) []) = fun _ => 0 := by
      ext u
      simp [onHostScore]
    rw [h]
    exact integrable_zero _ _ _
  | cons hd tl ih =>
    obtain ⟨m,c⟩ := hd
    have h : onHostScore K a (fun u => polynomialValue (coordinateWeight K u) ((m,c)::tl)) =
        (fun u => (c:ℝ)*onHost K a (m.map edgeAt) u +
          onHostScore K a (fun v => polynomialValue (coordinateWeight K v) tl) u) := by
      funext u
      rw [← onHost_monomial]
      unfold onHostScore
      split <;> simp_all
    rw [h]
    exact ((onHost_integrable K μ a (m.map edgeAt)).const_mul _).add ih

private theorem polynomial_cons_onHost
    (K : DecoratedSampler Ω) (a : SixHosts) (m : Monomial) (c : ℤ) (tail : SparsePolynomial) :
    onHostScore K a (fun u => polynomialValue (coordinateWeight K u) ((m,c)::tail)) =
      (fun u => (c:ℝ)*onHost K a (m.map edgeAt) u +
        onHostScore K a (fun v => polynomialValue (coordinateWeight K v) tail) u) := by
  classical
  funext u
  rw [← onHost_monomial]
  unfold onHostScore
  split <;> simp_all

theorem evaluate_actualMoment
    (K : DecoratedSampler Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (mask : ℕ) (p : SparsePolynomial) :
    evaluateHostPolynomial (coordinateMoment (actualMoment K μ)) mask p =
      scoreIntegral K μ (graphOfMask mask) (fun u => polynomialValue (coordinateWeight K u) p) := by
  classical
  induction p with
  | nil => simp [evaluateHostPolynomial,scoreIntegral,onHostScore]
  | cons hd tl ih =>
    obtain ⟨m,c⟩ := hd
    simp only [evaluateHostPolynomial,List.map_cons,List.sum_cons]
    change ((c:ℝ)*actualMoment K μ (graphOfMask mask) (m.map edgeAt)) +
      evaluateHostPolynomial (coordinateMoment (actualMoment K μ)) mask tl = _
    rw [ih]
    unfold scoreIntegral actualMoment
    rw [polynomial_cons_onHost,integral_add
      ((onHost_integrable K μ (graphOfMask mask) (m.map edgeAt)).const_mul _)
      (onHostPolynomial_integrable K μ _ tl),integral_const_mul]

/-- Swap colors on the very same seeds and weights before evaluating the
color-symmetrized certificate. -/
def DecoratedSampler.swap (K : DecoratedSampler Ω) : DecoratedSampler Ω where
  color s := !K.color s
  weight := K.weight
  measurable_color := (measurable_of_countable Bool.not).comp K.measurable_color
  measurable_weight := K.measurable_weight
  bounded_weight := K.bounded_weight

theorem sampledHost_swap (K : DecoratedSampler Ω) (u : Slot → Ω) :
    sampledHost K.swap u = (sampledHost K u)ᶜ := by
  ext i j
  by_cases hd : i=j
  · subst j
    simp
  · rw [sampledHost_adj _ _ hd,SimpleGraph.compl_adj,sampledHost_adj _ _ hd]
    simp [hd,DecoratedSampler.swap]

theorem sampledWeight_swap (K : DecoratedSampler Ω) (u : Slot → Ω) (e : Sym2 SixVertex) :
    sampledWeight K.swap u e = sampledWeight K u e := by
  induction e using Sym2.inductionOn with
  | _ i j => rw [sampledWeight_mk,sampledWeight_mk]; rfl

theorem actualMoment_swap (K : DecoratedSampler Ω) (μ : Measure Ω)
    (a : SixHosts) (m : List (Sym2 SixVertex)) :
    actualMoment K.swap μ a m = actualMoment K μ aᶜ m := by
  unfold actualMoment
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    have he : sampledHost K.swap u = a ↔ sampledHost K u = aᶜ := by
      rw [sampledHost_swap]
      exact compl_eq_comm.trans eq_comm
    unfold onHost
    by_cases h : sampledHost K u = aᶜ
    · rw [if_pos h,if_pos (he.mpr h)]
      rfl
    · rw [if_neg h,if_neg (he.not.mpr h)]

theorem evaluate_classMoment
    (K : DecoratedSampler Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (mask : ℕ) (p : SparsePolynomial) :
    evaluateHostPolynomial (coordinateMoment (classMoment K μ)) mask p =
      (orbitCard (graphOfMask mask):ℝ) *
        ((scoreIntegral K μ (graphOfMask mask) (fun u => polynomialValue (coordinateWeight K u) p) +
          scoreIntegral K.swap μ (graphOfMask mask) (fun u => polynomialValue (coordinateWeight K.swap u) p))/2) := by
  rw [← evaluate_actualMoment K μ,← evaluate_actualMoment K.swap μ]
  induction p with
  | nil => simp [evaluateHostPolynomial]
  | cons hd tl ih =>
    obtain ⟨m,c⟩ := hd
    have h : coordinateMoment (classMoment K μ) ⟨mask,m⟩ =
        (orbitCard (graphOfMask mask):ℝ) *
        ((coordinateMoment (actualMoment K μ) ⟨mask,m⟩ +
          coordinateMoment (actualMoment K.swap μ) ⟨mask,m⟩) / 2) := by
      simp only [coordinateMoment,classMoment,symmetricMoment,colorAverage,actualMoment_swap]
    simp only [evaluateHostPolynomial,List.map_cons,List.sum_cons] at ⊢ ih
    rw [h,ih]
    ring

theorem bits_eq_of_host_eq {m n : ℕ} (h : graphOfMask m = graphOfMask n) (e : EdgeSlot) :
    m.testBit e.val = n.testBit e.val := by
  obtain ⟨i,j,hne,_,hpos⟩ := position_exists e
  have he := congrArg (fun H : SixHosts => H.Adj i j) h
  change (i ≠ j ∧ m.testBit (edgeBitIndex i j) = true) =
    (i ≠ j ∧ n.testBit (edgeBitIndex i j) = true) at he
  have hp : edgeBitIndex i j = e.val := (position_val hne).symm.trans (congrArg Fin.val hpos)
  rw [hp] at he
  have HE : (m.testBit e.val = true) = (n.testBit e.val = true) := by
    apply propext
    exact ⟨fun hm => ((Eq.mp he) ⟨hne,hm⟩).2,fun hn => ((Eq.mpr he) ⟨hne,hn⟩).2⟩
  cases hm : m.testBit e.val <;> cases hn : n.testBit e.val <;> simp_all

private theorem mask_feasible_at_host (K : DecoratedSampler Ω) (u : Slot → Ω) (mask : ℕ)
    (h : sampledHost K u = graphOfMask mask)
    (hf : MaskFeasible (hostMask K u) (fun e => K.weight (fullSeed u e))) :
    MaskFeasible mask (coordinateWeight K u) := by
  constructor
  · intro e
    exact (sampledWeight_box K u (edgeAt e))
  · intro i j k hij hjk h₁ h₂
    have bound : ∀ x y : Vertex, x < y → Flags.position x y < 15 := by decide
    have ab := bound i j hij
    have ac := bound i k (hij.trans hjk)
    have bc := bound j k hjk
    rw [coordinateWeight_valid K u ab,coordinateWeight_valid K u ac,coordinateWeight_valid K u bc]
    refine hf.cover _ _ _ hij hjk ?_ ?_
    · simpa only [bits_eq_of_host_eq h ⟨_,ab⟩,bits_eq_of_host_eq h ⟨_,ac⟩] using h₁
    · simpa only [bits_eq_of_host_eq h ⟨_,ab⟩,bits_eq_of_host_eq h ⟨_,bc⟩] using h₂

theorem classMoment_supportsFeasible
    (K : DecoratedSampler Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hK : ∀ᵐ u ∂(Measure.pi fun _ : Slot => μ),
      MaskFeasible (hostMask K u) (fun e => K.weight (fullSeed u e)))
    (hSwap : ∀ᵐ u ∂(Measure.pi fun _ : Slot => μ),
      MaskFeasible (hostMask K.swap u) (fun e => K.swap.weight (fullSeed u e))) :
    SupportsFeasible (coordinateMoment (classMoment K μ)) := by
  classical
  intro graph p hp
  rw [evaluate_classMoment]
  apply mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  have hnon (J : DecoratedSampler Ω)
      (hJ : ∀ᵐ u ∂(Measure.pi fun _ : Slot => μ),
        MaskFeasible (hostMask J u) (fun e => J.weight (fullSeed u e))) :
      scoreIntegral J μ (graphOfMask (graphMask graph))
        (fun u => polynomialValue (coordinateWeight J u) p) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [hJ] with u hu
    unfold onHostScore
    split
    · rename_i H
      exact hp _ (feasibleGraphCode (mask_feasible_at_host J u _ H hu))
    · exact le_rfl
  exact add_nonpos (hnon K hK) (hnon K.swap hSwap)

end Jacobson.Certificate.Sampling

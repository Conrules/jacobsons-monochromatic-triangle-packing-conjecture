import Jacobson.EffectiveSupportPentagonObjective
import Jacobson.EffectiveSupportVarianceOrbit

namespace Jacobson.Certificate.Sampling

open Jacobson.EffectiveSupport Jacobson.MomentLimit
open Jacobson.Certificate.LightPentagon Relabeling
open scoped BigOperators

private def fivePair (e : Fin 10) : Fin 5 × Fin 5 :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)] e

private theorem fivePair_lt : ∀ e, (fivePair e).1 < (fivePair e).2 := by decide

private theorem edgeBitIndex_lt_of_ne :
    ∀ i j : Fin 6, i ≠ j → edgeBitIndex i j < 15 := by decide

/-- The raw certificate coordinate of an edge in the five-root omission. -/
def omissionEdge (o : Fin 6) (i j : Fin 5) : ℕ :=
  edgeBitIndex (o.succAbove i) (o.succAbove j)

def lightOmissionBit (mask : ℕ) (o : Fin 6) : Bool :=
  decide (redRegularFive (fun i j => mask.testBit (omissionEdge o i j)))

/-- Each omission contributes one sixth of the light score. At
threshold one tenth, multiplying this score by 60 clears all
denominators. The quadratic terms are summed over both orders. -/
def lightOmissionPolynomial (mask : ℕ) (o : Fin 6) : SparsePolynomial :=
  if lightOmissionBit mask o then
    let p (e : Fin 10) := omissionEdge o (fivePair e).1 (fivePair e).2
    ([],10)::(List.ofFn (fun e : Fin 10 => ([p e],-101)))++
      (List.ofFn (fun e : Fin 10 => List.ofFn (fun f : Fin 10 => ([p e,p f],10)))).flatten
  else []

def lightPentagonPolynomial (mask : ℕ) : SparsePolynomial :=
  (List.ofFn (lightOmissionPolynomial mask)).flatten

private theorem polynomialValue_flatten' (w : ℕ → ℝ) (L : List SparsePolynomial) :
    polynomialValue w L.flatten = (L.map (polynomialValue w)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [polynomialValue_append,ih]

noncomputable def omissionWeight (w : ℕ → ℝ) (o : Fin 6) : ℝ :=
  ∑ e : Fin 10, w (omissionEdge o (fivePair e).1 (fivePair e).2)

theorem lightOmissionPolynomial_value (mask : ℕ) (w : ℕ → ℝ) (o : Fin 6) :
    polynomialValue w (lightOmissionPolynomial mask o) =
      10*scoreAt (1/10) (lightOmissionBit mask o) (omissionWeight w o) := by
  cases h : lightOmissionBit mask o
  · simp [lightOmissionPolynomial,h,scoreAt,scoreFactor]
  · let x (e : Fin 10) := w (omissionEdge o (fivePair e).1 (fivePair e).2)
    have hlin : (∑ e : Fin 10, (-101:ℝ)*x e) = -101*∑ e, x e := by
      rw [Finset.mul_sum]
    have hrow (e : Fin 10) : (∑ f : Fin 10, (10:ℝ)*(x e*x f)) =
        (10*x e)*(∑ f, x f) := by
      simp only [Finset.mul_sum,mul_assoc]
    have hquad : (∑ e : Fin 10, ∑ f : Fin 10, (10:ℝ)*(x e*x f)) =
        10*(∑ e, x e)^2 := by
      simp only [hrow,← Finset.sum_mul,← Finset.mul_sum]
      ring
    simp only [lightOmissionPolynomial,h,if_true]
    rw [polynomialValue_append,polynomialValue_cons,polynomialValue_flatten']
    simp only [polynomialValue,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
      monomialValue,List.map_nil,List.prod_nil,List.map_cons,List.prod_cons,mul_one,Int.cast_ofNat,
      Int.cast_neg,scoreAt,scoreFactor,omissionWeight]
    change 10+(∑ e, (-101:ℝ)*x e)+
      (∑ e, ∑ f, (10:ℝ)*(x e*x f)) = 10*((1-(∑ e, x e)/10)*(1-(∑ e, x e)/(1/10)))
    rw [hlin,hquad]
    ring

theorem lightPentagonPolynomial_value (mask : ℕ) (w : ℕ → ℝ) :
    polynomialValue w (lightPentagonPolynomial mask) =
      10*∑ o : Fin 6, scoreAt (1/10) (lightOmissionBit mask o) (omissionWeight w o) := by
  simp only [lightPentagonPolynomial,polynomialValue_flatten',List.map_ofFn,List.sum_ofFn,
    Function.comp_apply,lightOmissionPolynomial_value,Finset.mul_sum]

private theorem omissionVertex_slot (o : Fin 6) (i : Fin 5) :
    (o.succAbove i).castAdd 15 = omissionSlots o i := rfl

theorem omissionEdge_lt (o : Fin 6) {i j : Fin 5} (h : i ≠ j) :
    omissionEdge o i j < 15 :=
  edgeBitIndex_lt_of_ne _ _ (Fin.succAbove_right_injective.ne h)

variable (S : Example) [MeasurableSpace S.V] [MeasurableSingletonClass S.V]

private theorem sampled_omission_decoration (u : Slot → S.V)
    (o : Fin 6) {i j : Fin 5} (h : i ≠ j) :
    (hostMask S.model.sampler u).testBit (omissionEdge o i j) =
      FiniteModel.asBool (S.model.color (u (omissionSlots o i)) (u (omissionSlots o j))) ∧
    coordinateWeight S.model.sampler u (omissionEdge o i j) =
      S.model.weight (u (omissionSlots o i)) (u (omissionSlots o j)) := by
  let a := o.succAbove i
  let b := o.succAbove j
  have hh : a ≠ b := Fin.succAbove_right_injective.ne h
  obtain ⟨h₁,h₂⟩ := position_sorted hh
  rw [hostMask_testBit _ _ (omissionEdge_lt o h),coordinateWeight_valid _ _ (omissionEdge_lt o h)]
  change FiniteModel.asBool (S.model.color (u (firstVertex (edgeBitIndex a b)))
    (u (secondVertex (edgeBitIndex a b)))) = _ ∧
    S.model.weight (u (firstVertex (edgeBitIndex a b))) (u (secondVertex (edgeBitIndex a b))) = _
  rw [← position_val hh,h₁,h₂]
  rcases le_total a b with hab|hba
  · rw [min_eq_left hab,max_eq_right hab]
    exact ⟨rfl,rfl⟩
  · rw [min_eq_right hba,max_eq_left hba]
    exact ⟨congrArg FiniteModel.asBool (S.model.color_symm _ _),S.model.weight_symm _ _⟩

private theorem omissionColor_onHost (u : Slot → S.V) (mask : ℕ)
    (hhost : sampledHost S.model.sampler u = graphOfMask mask)
    (o : Fin 6) {i j : Fin 5} (h : i ≠ j) :
    mask.testBit (omissionEdge o i j) =
      FiniteModel.asBool (S.model.color (u (omissionSlots o i)) (u (omissionSlots o j))) := by
  have h := bits_eq_of_host_eq hhost ⟨omissionEdge o i j,omissionEdge_lt o h⟩
  exact h.symm.trans (sampled_omission_decoration S u o ‹i ≠ j›).1

theorem lightOmissionBit_onHost (u : Slot → S.V) (mask : ℕ)
    (hhost : sampledHost S.model.sampler u = graphOfMask mask) (o : Fin 6) :
    lightOmissionBit mask o = S.model.pentagonBit (fun i => u (omissionSlots o i)) := by
  rw [pentagonBit_eq_degree_test]
  apply Bool.eq_iff_iff.mpr
  simp only [lightOmissionBit,decide_eq_true_eq]
  unfold redRegularFive
  have h (i j : Fin 5) :
      (if j=i then (0:ℕ) else if mask.testBit (omissionEdge o i j) then 1 else 0) =
        if j=i then 0 else if FiniteModel.asBool
          (S.model.color (u (omissionSlots o i)) (u (omissionSlots o j))) then 1 else 0 := by
    by_cases hij : j=i
    · simp only [if_pos hij]
    · simp only [if_neg hij,omissionColor_onHost S u mask hhost o (Ne.symm hij)]
  simp only [h]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1000000 in
private theorem ten_unordered_pairs (w : Fin 5 → Fin 5 → ℝ) (hsym : ∀ i j, w i j = w j i) :
    (∑ e : Fin 10, w (fivePair e).1 (fivePair e).2) =
      (∑ i : Fin 5, ∑ j : Fin 5, if i=j then 0 else w i j)/2 := by
  have h₅ (v : Fin 5 → ℝ) : (∑ i, v i) = v 0+v 1+v 2+v 3+v 4 := by
    simp [Fin.sum_univ_succ,add_assoc]
  have h₁₀ (v : Fin 10 → ℝ) : (∑ i, v i) =
      v 0+v 1+v 2+v 3+v 4+v 5+v 6+v 7+v 8+v 9 := by
    simp [Fin.sum_univ_succ,add_assoc]
  simp only [h₅,h₁₀]
  norm_num [fivePair,Fin.ext_iff]
  rw [hsym 1 0,hsym 2 0,hsym 2 1,hsym 3 0,hsym 3 1,hsym 3 2,
    hsym 4 0,hsym 4 1,hsym 4 2,hsym 4 3]
  ring_nf
  rfl

theorem omissionWeight_onSample (u : Slot → S.V) (o : Fin 6) :
    omissionWeight (coordinateWeight S.model.sampler u) o =
      S.model.pentagonTupleWeight (fun i => u (omissionSlots o i)) := by
  let w (i j : Fin 5) := S.model.weight (u (omissionSlots o i)) (u (omissionSlots o j))
  unfold omissionWeight
  refine (Finset.sum_congr rfl (fun e _ => (sampled_omission_decoration S u o
    (ne_of_lt (fivePair_lt e))).2)).trans ?_
  exact ten_unordered_pairs w (fun i j => S.model.weight_symm _ _)

noncomputable def finiteLightScore (u : Slot → S.V) : ℝ :=
  (∑ o : Fin 6, let a := fun i => u (omissionSlots o i)
      scoreAt (1/10) (S.model.pentagonBit a) (S.model.pentagonTupleWeight a))/6

theorem lightPentagonPolynomial_onHost (u : Slot → S.V) (mask : ℕ)
    (hhost : sampledHost S.model.sampler u = graphOfMask mask) :
    polynomialValue (coordinateWeight S.model.sampler u) (lightPentagonPolynomial mask) =
      60*finiteLightScore S u := by
  rw [lightPentagonPolynomial_value]
  simp only [lightOmissionBit_onHost S u mask hhost,omissionWeight_onSample S u,finiteLightScore]
  ring

/-- A numerical check of the polynomial on actual hosts is therefore a
check of the manuscript's original five-draw expectation, with the
factor of sixty coming solely from integer scaling. -/
theorem integral_lightPentagonPolynomial :
    (∫ u, polynomialValue (coordinateWeight S.model.sampler u)
      (lightPentagonPolynomial (hostMask S.model.sampler u))
       ∂EffectiveSupport.Sampling.seedLaw S.model.seedMeasure Slot) =
    60*S.meanPentagonScore (1/10) := by
  simp_rw [lightPentagonPolynomial_onHost S _ _ rfl,MeasureTheory.integral_const_mul]
  rw [show (∫ u, finiteLightScore S u ∂EffectiveSupport.Sampling.seedLaw S.model.seedMeasure Slot) =
    S.meanPentagonScore (1/10) from integral_light_omission_average S (1/10)]

#print axioms lightPentagonPolynomial_value
#print axioms lightPentagonPolynomial_onHost
#print axioms integral_lightPentagonPolynomial

end Jacobson.Certificate.Sampling


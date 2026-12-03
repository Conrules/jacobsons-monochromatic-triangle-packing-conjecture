import Jacobson.CertificateFourLookup

namespace Jacobson.Certificate.Cost.UniversalLower

open Sampling Relabeling MeasureTheory
open scoped BigOperators

private def outsideBits (mask : ℕ) (p : EdgeSlot) : ℕ :=
  extractMask mask (outsidePositions p.val)

private theorem outsideBits_lt (mask : ℕ) (p : EdgeSlot) : outsideBits mask p < 64 := by
  unfold outsideBits
  rw [Flags.extractMask_eq_encodeBits,outside_positions_exact,List.map_ofFn]
  exact (by simpa using encodeBits_lt (List.ofFn (fun i : FourEdge =>
    mask.testBit (outsideEdgePosition p i).val)))

private theorem outsideBits_testBit (mask : ℕ) (p : EdgeSlot) (i : FourEdge) :
    (outsideBits mask p).testBit i.val = mask.testBit (outsideEdgePosition p i).val := by
  apply Flags.extractMask_bit
  rw [outside_positions_exact]
  rw [List.getElem?_ofFn,dif_pos i.isLt]

private theorem outsideBits_permutation (g : SixPermutations) (p : EdgeSlot) {a b : ℕ}
    (h : ∀ e : EdgeSlot, a.testBit e.val = b.testBit (edgePerm g e).val) :
    outsideBits a p = remapFour (outsidePerm g p) (outsideBits b (edgePerm g p)) := by
  change extractMask a (outsidePositions p.val) = _
  unfold remapFour
  rw [Flags.extractMask_eq_encodeBits,outside_positions_exact,List.map_ofFn]
  apply congrArg encodeBits
  congr 1
  funext i
  rw [Function.comp_apply,h,outsideBits_testBit]
  change b.testBit (edgePerm g (outsideEdgePosition p i)).val =
    b.testBit (outsideEdgePosition (edgePerm g p) (smallPerm (outsidePerm g p) i)).val
  rw [outsidePerm_edge]

private theorem sum_ofFn_zipIdx (x : FourEdge → ℕ) (f : ℕ → ℕ → ℝ) :
    (((List.ofFn x).zipIdx.map fun (v,i) => f v i).sum) = ∑ i : FourEdge, f (x i) i.val := by
  have h : (List.ofFn x).zipIdx.map (fun (v,i) => f v i) =
      List.ofFn (fun i : FourEdge => f (x i) i.val) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
  rw [h,List.sum_ofFn]

theorem testValue_outside (w : ℕ → ℝ) (coeff : TestCoefficients) (mask : ℕ) (p : EdgeSlot) (c : Bool) :
    polynomialValue w (testPolynomial table coeff (outsideBits mask p) (outsidePositions p.val) c) =
      (coeff (table.plain (outsideBits mask p)) c:ℝ) +
        ∑ i : FourEdge, (coeff (table.withMark (outsideBits mask p) i.val) c:ℝ) *
          w (outsideEdgePosition p i).val := by
  rw [outside_positions_exact]
  simp only [testPolynomial,monomialValue,List.map_nil,List.prod_nil,mul_one,
    polynomialValue,List.map_map,Function.comp_def,List.map_cons,List.prod_cons]
  exact congrArg ((coeff (table.plain (outsideBits mask p)) c:ℝ) + ·)
    (sum_ofFn_zipIdx (fun i => (outsideEdgePosition p i).val)
      (fun v i => (coeff (table.withMark (outsideBits mask p) i) c:ℝ)*w v))

private theorem test_equivariant (coeff : TestCoefficients) (g : SixPermutations) (p : EdgeSlot) (c : Bool)
    {a b : ℕ} {w v : ℕ → ℝ} (h : ∀ e : EdgeSlot, a.testBit e.val = b.testBit (edgePerm g e).val)
    (hw : ∀ e : EdgeSlot, w e.val = v (edgePerm g e).val) :
    polynomialValue w (testPolynomial table coeff (outsideBits a p) (outsidePositions p.val) c) =
      polynomialValue v (testPolynomial table coeff
        (outsideBits b (edgePerm g p)) (outsidePositions (edgePerm g p).val) c) := by
  let m : Fin 64 := ⟨outsideBits b (edgePerm g p),outsideBits_lt b (edgePerm g p)⟩
  let σ := outsidePerm g p
  have hl := four_table_equivariant m σ
  have eq : outsideBits a p = remapFour σ m.val := outsideBits_permutation g p h
  rw [testValue_outside,testValue_outside,eq,hl.1]
  congr 1
  have hsum := Equiv.sum_comp (smallPerm σ) (fun i : FourEdge =>
    (coeff (table.withMark (outsideBits b (edgePerm g p)) i.val) c:ℝ) *
      v (outsideEdgePosition (edgePerm g p) i).val)
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hl.2 i,hw,← outsidePerm_edge]
  rfl

private theorem edge_equivariant (coeff : TestCoefficients) (num den : ℤ) (g : SixPermutations) (p : EdgeSlot)
    {a b : ℕ} {w v : ℕ → ℝ} (h : ∀ e : EdgeSlot, a.testBit e.val = b.testBit (edgePerm g e).val)
    (hw : ∀ e : EdgeSlot, w e.val = v (edgePerm g e).val) :
    polynomialValue w (edgePolynomial table coeff num den a p.val) =
      polynomialValue v (edgePolynomial table coeff num den b (edgePerm g p).val) := by
  unfold edgePolynomial
  simp only [polynomialValue_append,polynomialValue_mul,fee_value,h p,hw p]
  exact congrArg₂ (·+·)
    (congrArg (· * _) (test_equivariant coeff g p false h hw))
    (congrArg (· * _) (test_equivariant coeff g p true h hw))

set_option maxHeartbeats 1200000 in
/-- Every vertex permutation preserves the signed fee polynomial when
the host mask and edge weights are transported together. -/
theorem feePolynomial_equivariant_for (coeff : TestCoefficients) (num den : ℤ) (g : SixPermutations)
    {a b : ℕ} {w v : ℕ → ℝ} (h : ∀ e : EdgeSlot, a.testBit e.val = b.testBit (edgePerm g e).val)
    (hw : ∀ e : EdgeSlot, w e.val = v (edgePerm g e).val) :
    polynomialValue w (hostPolynomial table coeff num den a) =
      polynomialValue v (hostPolynomial table coeff num den b) := by
  have hv (x : ℕ → ℝ) (m : ℕ)
      (ps : List ℕ) :
      polynomialValue x (ps.flatMap (edgePolynomial table coeff num den m)) =
      (ps.map (fun p => polynomialValue x (edgePolynomial table coeff num den m p))).sum := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp only [List.flatMap_cons, List.map_cons, List.sum_cons, polynomialValue_append, ih]
  have e : Projected.edgeIndices = List.ofFn (fun i : EdgeSlot => i.val) := by decide
  have sumForm (x : ℕ → ℝ) (m : ℕ) :
      polynomialValue x (hostPolynomial table coeff num den m) =
        ∑ i : EdgeSlot, polynomialValue x (edgePolynomial table coeff num den m i.val) := by
    unfold hostPolynomial
    rw [hv,e,List.map_ofFn,List.sum_ofFn]
    rfl
  rw [sumForm,sumForm]
  exact Fintype.sum_equiv (edgePerm g) _ _ (fun p => edge_equivariant coeff num den g p h hw)


theorem feePolynomial_equivariant (g : SixPermutations)
    {a b : ℕ} {w v : ℕ → ℝ} (h : ∀ e : EdgeSlot, a.testBit e.val = b.testBit (edgePerm g e).val)
    (hw : ∀ e : EdgeSlot, w e.val = v (edgePerm g e).val) :
    polynomialValue w (hostPolynomial table signedWeight numerator denominator a) =
      polynomialValue v (hostPolynomial table signedWeight numerator denominator b) :=
  feePolynomial_equivariant_for signedWeight numerator denominator g h hw

end Jacobson.Certificate.Cost.UniversalLower



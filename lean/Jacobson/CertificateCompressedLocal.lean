import Jacobson.CertificateLocal
import Jacobson.CertificatePackedGramPSD
import Mathlib.Algebra.BigOperators.Fin

namespace Jacobson.Certificate.Local

open Projected Orbits PackedGram

private def variableMonomial (i : Fin 16) : Monomial :=
  if i.val = 0 then [] else [i.val - 1]

private def matrixPolynomial (coefficients : List Int) : SparsePolynomial :=
  (List.ofFn fun j : Fin 16 => List.ofFn fun i : Fin 16 =>
    (sortMonomial (variableMonomial i ++ variableMonomial j),
      coefficients[16 * j.val + i.val]?.getD 0)).flatten

private theorem polynomialValue_flatten (weight : Nat → Real) (polynomials : List SparsePolynomial) :
    polynomialValue weight polynomials.flatten =
      (polynomials.map (polynomialValue weight)).sum := by
  induction polynomials with
  | nil => rfl
  | cons hd tail ih => simp [List.flatten_cons, ih]

private theorem matrixPolynomial_value (coefficients : List Int) (weight : Nat → Real) :
    polynomialValue weight (matrixPolynomial coefficients) =
      matrixValue 16 coefficients (fun i => monomialValue weight (variableMonomial i)) := by
  simp only [matrixPolynomial, polynomialValue_flatten, matrixValue, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  simp only [polynomialValue, List.map_ofFn, Function.comp_apply, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  rw [monomialValue_sort]
  simp only [monomialValue, List.map_append, List.prod_append, mul_assoc]

structure SquareForm where
  factor : Nat
  baseBits : Nat
  vectors : List RankVector
  matrix : List Int

def SquareForm.check (form : SquareForm) : Bool :=
  (form.vectors.all fun row => row.vector.length == 16) &&
    checkSlice (2 ^ form.baseBits) 16 0 16 form.vectors form.matrix

def SquareForm.polynomial (form : SquareForm) (graph : String) : SparsePolynomial :=
  scalePolynomial (-1)
    (mulPolynomial (finiteFacet (squareFacets graph) form.factor)
      (matrixPolynomial form.matrix))

theorem SquareForm.nonpositive_of_exact (form : SquareForm)
    (shape : ∀ row ∈ form.vectors, row.vector.length = 16)
    (exactMatrix : sumCoefficients (16 * 16) (form.vectors.map (RankVector.slice 0 16)) =
      form.matrix)
    {graph : String} {weight : Nat → Real} (cover : Feasible graph weight) :
    polynomialValue weight (form.polynomial graph) ≤ 0 := by
  have hPSD := full_matrix_nonnegative 16 form.vectors form.matrix
    shape exactMatrix
    (fun i => monomialValue weight (variableMonomial i))
  rw [SquareForm.polynomial, polynomialValue_scale, polynomialValue_mul, matrixPolynomial_value]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (mul_nonneg (finiteFacet_nonnegative _ _ (squareFacets_nonnegative cover) _) hPSD)

theorem SquareForm.nonpositive (form : SquareForm) (accepted : form.check = true)
    {graph : String} {weight : Nat → Real} (cover : Feasible graph weight) :
    polynomialValue weight (form.polynomial graph) ≤ 0 := by
  obtain ⟨hlen, hmat⟩ := Bool.and_eq_true_iff.mp accepted
  exact form.nonpositive_of_exact
    (fun row hr => beq_iff_eq.mp (List.all_eq_true.mp hlen row hr))
    (slice_sound (2 ^ form.baseBits) 16 0 16 form.vectors form.matrix hmat) cover

structure CompressedHost where
  graph : String
  degreeThree : Bool
  productBlocks : List (List (List Nat × Nat))
  forms : List SquareForm
  coefficients : List Int

def CompressedHost.rawHost (host : CompressedHost) : RawHost :=
  ⟨graphMask host.graph, host.degreeThree, host.coefficients⟩

def CompressedHost.constraints (host : CompressedHost) : List SparsePolynomial :=
  (host.productBlocks.map fun p =>
    normalizedPolynomial (negativeProducts (basicFacets host.graph) p)) ++
  (host.forms.map fun form => normalizedPolynomial (form.polynomial host.graph))

def CompressedHost.check (host : CompressedHost) : Bool :=
  host.rawHost.check && host.forms.all SquareForm.check &&
    matchesFast (rawHostPolynomial host.rawHost) (compactSum 8 host.constraints)

theorem CompressedHost.sound_of_value (host : CompressedHost) (weight : Nat → Real)
    (cover : Feasible host.graph weight)
    (forms : ∀ form ∈ host.forms, polynomialValue weight (form.polynomial host.graph) ≤ 0)
    (same : polynomialValue weight (rawHostPolynomial host.rawHost) =
      (host.constraints.map (polynomialValue weight)).sum) :
    polynomialValue weight (rawHostPolynomial host.rawHost) ≤ 0 := by
  rw [same]
  apply sum_nonpositive
  intro p hp
  obtain ⟨constraint, hc, rfl⟩ := List.mem_map.mp hp
  rw [CompressedHost.constraints, List.mem_append] at hc
  rcases hc with hproduct | hform
  · obtain ⟨products, _, rfl⟩ := List.mem_map.mp hproduct
    rw [polynomialValue_normalized]
    exact negativeProducts_nonpositive _ weight (basicFacets_nonnegative cover) products
  · obtain ⟨form, occurs, rfl⟩ := List.mem_map.mp hform
    rw [polynomialValue_normalized]
    exact forms form occurs

theorem CompressedHost.sound_of_exact (host : CompressedHost) (weight : Nat → Real)
    (cover : Feasible host.graph weight)
    (forms : ∀ form ∈ host.forms, polynomialValue weight (form.polynomial host.graph) ≤ 0)
    (same : matchesFast (rawHostPolynomial host.rawHost) (compactSum 8 host.constraints) = true) :
    polynomialValue weight (rawHostPolynomial host.rawHost) ≤ 0 :=
  host.sound_of_value weight cover forms
    ((polynomialValue_eq_of_matchesFast weight same).trans (compactSum_value _ _ _))

theorem CompressedHost.sound (host : CompressedHost) (accepted : host.check = true)
    (weight : Nat → Real) (cover : Feasible host.graph weight) :
    polynomialValue weight (rawHostPolynomial host.rawHost) ≤ 0 := by
  obtain ⟨hshape, hpoly⟩ := Bool.and_eq_true_iff.mp accepted
  have hforms := (Bool.and_eq_true_iff.mp hshape).2
  exact host.sound_of_exact weight cover
    (fun form hf => form.nonpositive (List.all_eq_true.mp hforms form hf) cover) hpoly

theorem CompressedHost.rawValue_nonpositive (host : CompressedHost) (checked : host.check = true)
    (value : MomentFunction) (feasible : SupportsFeasible value) :
    host.rawHost.rawValue value ≤ 0 := by
  rw [rawValue_eq_polynomial]
  exact feasible host.graph (rawHostPolynomial host.rawHost) (host.sound checked)

theorem compressedSum_nonpositive (hosts : List CompressedHost)
    (checked : hosts.all CompressedHost.check = true)
    (value : MomentFunction) (feasible : SupportsFeasible value) :
    (hosts.map fun host => host.rawHost.rawValue value).sum ≤ 0 := by
  induction hosts with
  | nil => exact le_rfl
  | cons hd tail ih =>
    obtain ⟨hh, ht⟩ := Bool.and_eq_true_iff.mp checked
    exact add_nonpos (hd.rawValue_nonpositive hh value feasible) (ih ht)

end Jacobson.Certificate.Local

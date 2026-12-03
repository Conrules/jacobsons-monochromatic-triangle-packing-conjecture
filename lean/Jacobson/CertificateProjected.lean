import Jacobson.CertificateArithmetic
import Jacobson.CertificatePolynomial
import Mathlib.Tactic.Linarith

namespace Jacobson.Certificate.Projected

def edgeIndices : List Nat := List.range 15

def quadraticMonomials : List Monomial :=
  [] :: (edgeIndices.map fun i => [i]) ++
    (edgeIndices.flatMap fun i => (edgeIndices.filter (i ≤ ·)).map fun j => [i, j])

def edgeIndex (i j : Nat) : Nat := 5 * i - i * (i - 1) / 2 + (j - i - 1)

/-- The graph6 order runs over the second endpoint first. -/
def graph6Edge (code : String) (i j : Nat) : Bool :=
  let bitIndex := j * (j - 1) / 2 + i
  let codePoint := (code.toList[1 + bitIndex / 6]?.getD '?').toNat - 63
  codePoint.testBit (5 - bitIndex % 6)

def monochromaticTriangles (code : String) : List (Nat × Nat × Nat) :=
  let vertices := List.range 6
  vertices.flatMap fun i =>
    (vertices.filter (i < ·)).flatMap fun j =>
      ((vertices.filter (j < ·)).filter fun k =>
        graph6Edge code i j == graph6Edge code i k &&
          graph6Edge code i j == graph6Edge code j k).map fun k =>
        (edgeIndex i j, edgeIndex i k, edgeIndex j k)

def edgeVariable (e : Nat) : SparsePolynomial := [([e], 1)]
def complement (e : Nat) : SparsePolynomial := [([], 1), ([e], -1)]
def triangle (edges : Nat × Nat × Nat) : SparsePolynomial :=
  [([], -1), ([edges.1], 1), ([edges.2.1], 1), ([edges.2.2], 1)]

def basicFacets (code : String) : List SparsePolynomial :=
  edgeIndices.map edgeVariable ++ edgeIndices.map complement ++
    (monochromaticTriangles code).map triangle

structure Feasible (code : String) (weight : Nat → Real) : Prop where
  box : ∀ e, 0 ≤ weight e ∧ weight e ≤ 1
  cover : ∀ edges ∈ monochromaticTriangles code,
    1 ≤ weight edges.1 + weight edges.2.1 + weight edges.2.2

theorem basicFacets_nonnegative {code : String} {weight : Nat → Real}
    (feasible : Feasible code weight) :
    ∀ facet ∈ basicFacets code, 0 ≤ polynomialValue weight facet := by
  intro facet occurs
  simp only [basicFacets, List.mem_append, List.mem_map] at occurs
  rcases occurs with (⟨e, _, rfl⟩ | ⟨e, _, rfl⟩) | ⟨edges, he, rfl⟩
  · simpa [edgeVariable, polynomialValue, monomialValue] using (feasible.box e).1
  · simpa [complement, polynomialValue, monomialValue, sub_eq_add_neg] using
      sub_nonneg.mpr (feasible.box e).2
  · have hv := feasible.cover edges he
    simp [triangle, polynomialValue, monomialValue]
    linarith

def degreeTwoProjection (polynomial : SparsePolynomial) : SparsePolynomial :=
  (collectFast polynomial).map fun (m, c) =>
    if m.length ≤ 2 then (m, c) else ([], min 0 c)

theorem projection_le (weight : Nat → Real) (polynomial : SparsePolynomial)
    (box : ∀ e, 0 ≤ weight e ∧ weight e ≤ 1) :
    polynomialValue weight (degreeTwoProjection polynomial) ≤
      polynomialValue weight polynomial := by
  rw [← polynomialValue_collectFast weight polynomial]
  unfold degreeTwoProjection
  generalize collectFast polynomial = itself
  induction itself with
  | nil => simp
  | cons term rest ih =>
    cases term with
    | mk monomial coefficient =>
      simp only [List.map_cons]
      by_cases lowDegree : monomial.length ≤ 2
      · simp only [if_pos lowDegree, polynomialValue_cons]
        exact add_le_add (le_refl _) ih
      · simp only [if_neg lowDegree, polynomialValue_cons]
        have h := monomialValue_box weight box monomial
        exact add_le_add (coefficient_bound coefficient h.1 h.2) ih

theorem coefficientAt_clean (keys : List Monomial) (unique : keys.Nodup)
    (coefficients : Monomial → Int) (monomial : Monomial) :
    coefficientAt (keys.map fun m => (m, coefficients m)) monomial =
      if monomial ∈ keys then coefficients monomial else 0 := by
  induction keys with
  | nil => simp [coefficientAt]
  | cons hd tl ih =>
    obtain ⟨absent, tailUnique⟩ := List.nodup_cons.mp unique
    simp only [List.map_cons, coefficientAt, List.sum_cons]
    change (if hd = monomial then coefficients hd else 0) +
        coefficientAt (tl.map fun m => (m, coefficients m)) monomial =
      if monomial ∈ hd :: tl then coefficients monomial else 0
    rw [ih tailUnique]
    by_cases h : hd = monomial
    · subst monomial
      simp [absent]
    · simp [h, Ne.symm h]

def coefficientEnvelope (left right : SparsePolynomial) : SparsePolynomial :=
  (monomials (left ++ right)).map fun m => (m, min (coefficientAt left m) (coefficientAt right m))

theorem coefficientEnvelope_le (weight : Nat → Real) (left right : SparsePolynomial)
    (nonnegative : ∀ m, 0 ≤ monomialValue weight m) :
    polynomialValue weight (coefficientEnvelope left right) ≤ polynomialValue weight left ∧
      polynomialValue weight (coefficientEnvelope left right) ≤ polynomialValue weight right := by
  have coeff (m : Monomial) :
      coefficientAt (coefficientEnvelope left right) m =
        min (coefficientAt left m) (coefficientAt right m) := by
    rw [coefficientEnvelope, coefficientAt_clean _ (monomials_nodup _)]
    by_cases occurs : m ∈ monomials (left ++ right)
    · simp [occurs]
    · have l : m ∉ monomials left := by
        intro hm
        obtain ⟨term, ht, h⟩ := mem_monomials.mp hm
        exact occurs (mem_monomials.mpr ⟨term, List.mem_append_left _ ht, h⟩)
      have r : m ∉ monomials right := by
        intro hm
        obtain ⟨term, ht, h⟩ := mem_monomials.mp hm
        exact occurs (mem_monomials.mpr ⟨term, List.mem_append_right _ ht, h⟩)
      simp [occurs, coefficientAt_zero_of_absent left m l, coefficientAt_zero_of_absent right m r]
  exact ⟨polynomialValue_le weight _ left nonnegative fun m => by rw [coeff]; exact min_le_left _ _,
    polynomialValue_le weight _ right nonnegative fun m => by rw [coeff]; exact min_le_right _ _⟩

def finiteFacet (facets : List SparsePolynomial) (index : Nat) : SparsePolynomial :=
  facets[index]?.getD []

theorem finiteFacet_nonnegative (facets : List SparsePolynomial) (weight : Nat → Real)
    (nonnegative : ∀ p ∈ facets, 0 ≤ polynomialValue weight p) (index : Nat) :
    0 ≤ polynomialValue weight (finiteFacet facets index) := by
  match h : facets[index]? with
  | none => simp [finiteFacet, h]
  | some p =>
    simpa [finiteFacet, h] using nonnegative p (List.mem_of_getElem? h)

def negativeProducts (facets : List SparsePolynomial) (witness : List (List Nat × Nat)) :
    SparsePolynomial :=
  witness.flatMap fun (indices, multiplier) =>
    scalePolynomial (- (multiplier : Int))
      (indices.foldr (fun j p => mulPolynomial (finiteFacet facets j) p) [([], 1)])

theorem factors_nonnegative (facets : List SparsePolynomial) (weight : Nat → Real)
    (nonnegative : ∀ p ∈ facets, 0 ≤ polynomialValue weight p) (indices : List Nat) :
    0 ≤ polynomialValue weight
      (indices.foldr (fun j p => mulPolynomial (finiteFacet facets j) p) [([], 1)]) := by
  induction indices with
  | nil => simp [polynomialValue, monomialValue]
  | cons head rest ih =>
    simp only [List.foldr_cons, polynomialValue_mul]
    exact mul_nonneg (finiteFacet_nonnegative facets weight nonnegative head) ih

theorem negativeProducts_nonpositive (facets : List SparsePolynomial) (weight : Nat → Real)
    (nonnegative : ∀ p ∈ facets, 0 ≤ polynomialValue weight p)
    (witness : List (List Nat × Nat)) :
    polynomialValue weight (negativeProducts facets witness) ≤ 0 := by
  induction witness with
  | nil => simp [negativeProducts]
  | cons head rest ih =>
    cases head with
    | mk indices multiplier =>
      change polynomialValue weight
        (scalePolynomial (- (multiplier : Int))
          (indices.foldr (fun j p => mulPolynomial (finiteFacet facets j) p) [([], 1)]) ++
            negativeProducts facets rest) ≤ 0
      rw [polynomialValue_append, polynomialValue_scale]
      exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by simp)
        (factors_nonnegative facets weight nonnegative indices)) ih

def splitFacets (code : String) (edge numerator denominator : Nat) (left : Bool) :
    List SparsePolynomial :=
  let sign : Int := if left then 1 else -1
  [ [([], 1)] ] ++ basicFacets code ++
    [ [([], sign * numerator), ([edge], -sign * denominator)] ]

theorem splitFacets_nonnegative {code : String} {weight : Nat → Real}
    (feasible : Feasible code weight) (edge numerator denominator : Nat) (left : Bool)
    (side : if left then (denominator : Real) * weight edge ≤ (numerator : Real)
          else (numerator : Real) ≤ (denominator : Real) * weight edge) :
    ∀ facet ∈ splitFacets code edge numerator denominator left,
      0 ≤ polynomialValue weight facet := by
  intro facet occurs
  simp only [splitFacets, List.mem_append, List.mem_singleton] at occurs
  rcases occurs with (rfl | h) | rfl
  · simp [polynomialValue, monomialValue]
  · exact basicFacets_nonnegative feasible facet h
  · cases left <;> simp_all [polynomialValue, monomialValue]

inductive Witness where
  | cubic (terms : List (List Nat × Nat))
  | split (edge numerator denominator : Nat) (left right : List (List Nat × Nat))
  deriving Repr

def fromWitness (code : String) : Witness → SparsePolynomial
  | .cubic terms => degreeTwoProjection (negativeProducts (basicFacets code) terms)
  | .split edge numerator denominator left right =>
      coefficientEnvelope
        (normalizedPolynomial (negativeProducts (splitFacets code edge numerator denominator true) left))
        (normalizedPolynomial (negativeProducts (splitFacets code edge numerator denominator false) right))

theorem fromWitness_nonpositive {code : String} {weight : Nat → Real}
    (feasible : Feasible code weight) (witness : Witness) :
    polynomialValue weight (fromWitness code witness) ≤ 0 := by
  cases witness with
  | cubic terms =>
    exact (projection_le weight _ feasible.box).trans
      (negativeProducts_nonpositive _ weight (basicFacets_nonnegative feasible) terms)
  | split edge numerator denominator left right =>
    have hv := coefficientEnvelope_le weight
      (normalizedPolynomial (negativeProducts (splitFacets code edge numerator denominator true) left))
      (normalizedPolynomial (negativeProducts (splitFacets code edge numerator denominator false) right))
      (fun m => (monomialValue_box weight feasible.box m).1)
    rw [polynomialValue_normalized, polynomialValue_normalized] at hv
    rcases le_total ((denominator : Real) * weight edge) (numerator : Real) with h | h
    · exact hv.1.trans
        (negativeProducts_nonpositive _ weight
          (splitFacets_nonnegative feasible edge numerator denominator true h) left)
    · exact hv.2.trans
        (negativeProducts_nonpositive _ weight
          (splitFacets_nonnegative feasible edge numerator denominator false h) right)

structure Row where
  graph : String
  witness : Witness
  coefficients : List Int
  deriving Repr

def Row.polynomial (row : Row) : SparsePolynomial :=
  (quadraticMonomials.zip row.coefficients).filter fun term => term.2 != 0

def Row.check (row : Row) : Bool :=
  row.coefficients.length == quadraticMonomials.length &&
    matchesFast row.polynomial (fromWitness row.graph row.witness)

/-- An accepted finite row follows from the unit interval and the
monochromatic triangle-cover inequalities of its six-vertex host. -/
theorem Row.sound (row : Row) (accepted : row.check = true) (weight : Nat → Real)
    (feasible : Feasible row.graph weight) : polynomialValue weight row.polynomial ≤ 0 := by
  have checks : (row.coefficients.length == quadraticMonomials.length) = true ∧
      matchesFast row.polynomial (fromWitness row.graph row.witness) = true := by
    simpa only [Row.check, Bool.and_eq_true] using accepted
  rw [polynomialValue_eq_of_matchesFast weight checks.2]
  exact fromWitness_nonpositive feasible row.witness

end Jacobson.Certificate.Projected

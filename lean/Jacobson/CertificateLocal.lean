import Jacobson.CertificateOrbits

namespace Jacobson.Certificate.Local

open Projected Orbits

/-- The internal mask numbers edges in lexicographic endpoint order. -/
def graphMask (graph : String) : Nat :=
  ((edgeVertices.zipIdx).map fun ((i, j), edge) =>
    if graph6Edge graph i j then 2 ^ edge else 0).sum

def linearPolynomial (vector : List Int) : SparsePolynomial :=
  (([] :: (edgeIndices.map fun i => [i])).zip vector).filter fun term => term.2 != 0

structure Square where
  factor : Nat
  vector : List Int
  multiplier : Nat

def squareFacets (graph : String) : List SparsePolynomial :=
  [ [([], 1)] ] ++ basicFacets graph

theorem squareFacets_nonnegative {graph : String} {weight : Nat → Real}
    (feasible : Feasible graph weight) :
    ∀ p ∈ squareFacets graph, 0 ≤ polynomialValue weight p := by
  intro p hp
  simp only [squareFacets, List.mem_append, List.mem_singleton] at hp
  rcases hp with rfl | hp
  · simp [polynomialValue, monomialValue]
  · exact basicFacets_nonnegative feasible p hp

def Square.polynomial (graph : String) (square : Square) : SparsePolynomial :=
  let linear := linearPolynomial square.vector
  scalePolynomial (-(square.multiplier : Int))
    (mulPolynomial (finiteFacet (squareFacets graph) square.factor) (mulPolynomial linear linear))

theorem Square.nonpositive (square : Square) {graph : String} {weight : Nat → Real}
    (feasible : Feasible graph weight) : polynomialValue weight (square.polynomial graph) ≤ 0 := by
  simp only [Square.polynomial, polynomialValue_scale, polynomialValue_mul, Int.cast_neg, Int.cast_natCast]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _))
    (mul_nonneg (finiteFacet_nonnegative _ _ (squareFacets_nonnegative feasible) _)
      (mul_self_nonneg _))

def squarePolynomial (graph : String) (squares : List Square) : SparsePolynomial :=
  squares.flatMap fun square => square.polynomial graph

theorem squarePolynomial_nonpositive (squares : List Square) {graph : String} {weight : Nat → Real}
    (feasible : Feasible graph weight) : polynomialValue weight (squarePolynomial graph squares) ≤ 0 := by
  induction squares with
  | nil => exact le_rfl
  | cons head tail ih =>
    simp only [squarePolynomial, List.flatMap_cons, polynomialValue_append]
    exact add_nonpos (head.nonpositive feasible) ih

structure HostWitness where
  graph : String
  degreeThree : Bool
  productBlocks : List (List (List Nat × Nat))
  squareBlocks : List (List Square)
  coefficients : List Int

def HostWitness.rawHost (host : HostWitness) : RawHost :=
  ⟨graphMask host.graph, host.degreeThree, host.coefficients⟩

private def packAdjacent : List SparsePolynomial → List SparsePolynomial
  | [] => []
  | [p] => [p]
  | p :: q :: rest => normalizedPolynomial (p ++ q) :: packAdjacent rest

private theorem packAdjacent_value (ps : List SparsePolynomial) (weight : Nat → Real) :
    ((packAdjacent ps).map (polynomialValue weight)).sum =
      (ps.map (polynomialValue weight)).sum := by
  match ps with
  | [] => rfl
  | [p] => rfl
  | p :: q :: rest =>
    simp only [packAdjacent, List.map_cons, List.sum_cons, polynomialValue_normalized,
      polynomialValue_append, packAdjacent_value rest weight, add_assoc]

def compactSum : Nat → List SparsePolynomial → SparsePolynomial
  | 0, ps => ps.flatten
  | rounds + 1, ps => compactSum rounds (packAdjacent ps)

theorem compactSum_value (rounds : Nat) (ps : List SparsePolynomial) (weight : Nat → Real) :
    polynomialValue weight (compactSum rounds ps) = (ps.map (polynomialValue weight)).sum := by
  induction rounds generalizing ps with
  | zero =>
    induction ps with
    | nil => rfl
    | cons hd tl ih =>
      simp only [compactSum, List.flatten_cons, polynomialValue_append, List.map_cons, List.sum_cons]
      exact congrArg (polynomialValue weight hd + ·) ih
  | succ _ ih =>
    rw [compactSum, ih, packAdjacent_value]

def HostWitness.witnessBlocks (host : HostWitness) : List SparsePolynomial :=
  (host.productBlocks.map fun products =>
    normalizedPolynomial (negativeProducts (basicFacets host.graph) products)) ++
  (host.squareBlocks.map fun squares =>
    normalizedPolynomial (squarePolynomial host.graph squares))

def HostWitness.fromWitness (host : HostWitness) : SparsePolynomial :=
  compactSum 8 host.witnessBlocks

def rawHostPolynomial (host : RawHost) : SparsePolynomial :=
  host.basis.zip host.coefficients

def HostWitness.check (host : HostWitness) : Bool :=
  host.rawHost.check && matchesFast (rawHostPolynomial host.rawHost) host.fromWitness

theorem sum_nonpositive (values : List Real)
    (nonpositive : ∀ v ∈ values, v ≤ 0) : values.sum ≤ 0 := by
  induction values with
  | nil => exact le_rfl
  | cons hd tail ih =>
    exact add_nonpos (nonpositive hd List.mem_cons_self)
      (ih fun v hv => nonpositive v (List.mem_cons_of_mem _ hv))

theorem HostWitness.sound (host : HostWitness) (checked : host.check = true) (weight : Nat → Real)
    (feasible : Feasible host.graph weight) :
    polynomialValue weight (rawHostPolynomial host.rawHost) ≤ 0 := by
  rw [polynomialValue_eq_of_matchesFast weight (Bool.and_eq_true_iff.mp checked).2]
  rw [HostWitness.fromWitness, compactSum_value]
  apply sum_nonpositive
  intro v hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  rw [HostWitness.witnessBlocks, List.mem_append] at hp
  rcases hp with hproduct | hsquare
  · obtain ⟨products, _, rfl⟩ := List.mem_map.mp hproduct
    rw [polynomialValue_normalized]
    exact negativeProducts_nonpositive _ weight (basicFacets_nonnegative feasible) products
  · obtain ⟨squares, _, rfl⟩ := List.mem_map.mp hsquare
    rw [polynomialValue_normalized]
    exact squarePolynomial_nonpositive squares feasible

def evaluateHostPolynomial (value : MomentFunction) (mask : Nat) (p : SparsePolynomial) : Real :=
  (p.map fun (m, c) => (c : Real) * value ⟨mask, m⟩).sum

theorem rawValue_eq_polynomial (host : RawHost) (value : MomentFunction) :
    host.rawValue value = evaluateHostPolynomial value host.mask (rawHostPolynomial host) := by
  simp only [RawHost.rawValue, RawHost.terms, List.map_map, evaluateHostPolynomial, Term.value,
    rawHostPolynomial, Function.comp_def]

/-- The moment evaluation is supported by feasible weightings on each host.
This predicate is supplied by the host measure construction. -/
def SupportsFeasible (value : MomentFunction) : Prop :=
  ∀ (graph : String) (p : SparsePolynomial),
    (∀ weight, Feasible graph weight → polynomialValue weight p ≤ 0) →
    evaluateHostPolynomial value (graphMask graph) p ≤ 0

theorem HostWitness.rawValue_nonpositive (host : HostWitness) (checked : host.check = true)
    (value : MomentFunction) (feasible : SupportsFeasible value) :
    host.rawHost.rawValue value ≤ 0 := by
  rw [rawValue_eq_polynomial]
  exact feasible host.graph (rawHostPolynomial host.rawHost) (host.sound checked)

theorem rawSum_nonpositive (hosts : List HostWitness) (checked : hosts.all HostWitness.check = true)
    (value : MomentFunction) (feasible : SupportsFeasible value) :
    (hosts.map fun host => host.rawHost.rawValue value).sum ≤ 0 := by
  induction hosts with
  | nil => exact le_rfl
  | cons hd tail ih =>
    obtain ⟨hh, ht⟩ := Bool.and_eq_true_iff.mp checked
    exact add_nonpos (hd.rawValue_nonpositive hh value feasible) (ih ht)

end Jacobson.Certificate.Local

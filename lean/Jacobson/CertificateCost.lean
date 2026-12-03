import Jacobson.CertificatePolynomial
import Jacobson.CertificateProjected
import Jacobson.FlagSampling
import Mathlib.Data.List.Permutation

/-! The coefficients of the disjoint four-point test times one edge-fee row. -/

namespace Jacobson.Certificate.Cost

open Jacobson.FlagSampling

def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter (i < ·)).map fun j => (i, j)

def edgePairs : List (Nat × Nat) := pairs 6

def fourPairs : List (Nat × Nat) := pairs 4

def pairIndex (es : List (Nat × Nat)) (u v : Nat) : Nat :=
  es.idxOf (min u v, max u v)

def outsidePositions (e : Nat) : List Nat :=
  let p := edgePairs[e]!
  (List.range 15).filter fun k =>
    let q := edgePairs[k]!
    q.1 != p.1 && q.1 != p.2 && q.2 != p.1 && q.2 != p.2

def extractMask (mask : Nat) (positions : List Nat) : Nat :=
  (positions.zipIdx.foldl (fun s (j, i) =>
    s + if mask.testBit j then 2 ^ i else 0) 0)

def smallPermutations : List (List Nat) :=
  ([0, 1, 2, 3] : List Nat).permutations'.map fun positions =>
    fourPairs.map fun (a, b) => pairIndex fourPairs positions[a]! positions[b]!

/-- The eleven four-vertex graph6 templates from the source certificate,
decoded to lexicographic edge-bit masks. The order fixes the row indices. -/
def fourRepresentatives : List Nat := [0, 32, 48, 33, 56, 52, 13, 60, 45, 47, 63]

private def markedOrbit (mask pos : Nat) : Nat :=
  ((smallPermutations.filter fun p => extractMask mask p == mask).map
    fun p => p[pos]!).foldl min pos

private def orbitStarts (mask : Nat) : List Nat :=
  (List.range 6).filter fun pos => markedOrbit mask pos == pos

private def labeling (mask : Nat) : Option (Nat × List Nat) :=
  fourRepresentatives.zipIdx.findSome? fun (representative, index) =>
    (smallPermutations.find? fun p => extractMask representative p == mask).map
      fun permutation => (index, permutation)

def graphType (mask : Nat) : Nat :=
  ((labeling mask).getD (0, [])).1

def markedType (mask position : Nat) : Nat :=
  let (index, permutation) := (labeling mask).getD (0, [])
  let representative := fourRepresentatives[index]!
  let offset := ((fourRepresentatives.take index).map fun m => (orbitStarts m).length).sum
  fourRepresentatives.length + offset +
    (orbitStarts representative).idxOf (markedOrbit representative permutation[position]!)

structure Lookup where
  types : List Nat
  marked : List Nat

def Lookup.check (table : Lookup) : Bool :=
  table.types == (List.range 64).map graphType &&
  table.marked == (List.range 64).flatMap (fun mask =>
    (List.range 6).map (markedType mask))

def Lookup.plain (table : Lookup) (mask : Nat) : Nat := table.types[mask]!
def Lookup.withMark (table : Lookup) (mask loc : Nat) : Nat := table.marked[6 * mask + loc]!

def TestCoefficients := Nat → Bool → Int

def testPolynomial (table : Lookup) (coeff : TestCoefficients) (outsideMask : Nat)
    (positions : List Nat) (color : Bool) : SparsePolynomial :=
  ([], coeff (table.plain outsideMask) color) ::
    (positions.zipIdx.map fun (pos, loc) =>
      ([pos], coeff (table.withMark outsideMask loc) color))

def feePolynomial (num den : Int) (e : Nat) (observed testColor : Bool) :
    SparsePolynomial :=
  if observed = testColor then [([], -num), ([e], den)] else [([], -num)]

def edgePolynomial (table : Lookup) (coeff : TestCoefficients) (num den : Int)
    (mask e : Nat) : SparsePolynomial :=
  let outside := outsidePositions e
  let outsideMask := extractMask mask outside
  mulPolynomial (testPolynomial table coeff outsideMask outside false)
      (feePolynomial num den e (mask.testBit e) false) ++
    mulPolynomial (testPolynomial table coeff outsideMask outside true)
      (feePolynomial num den e (mask.testBit e) true)

def hostPolynomial (table : Lookup) (coeff : TestCoefficients) (num den : Int) (mask : Nat) :
    SparsePolynomial :=
  Projected.edgeIndices.flatMap (edgePolynomial table coeff num den mask)

theorem fee_value (weight : Nat → ℝ) (num den : Int) (e : Nat) (observed target : Bool) :
    polynomialValue weight (feePolynomial num den e observed target) =
      (den : ℝ) * (if observed = target then weight e else 0) - (num : ℝ) := by
  by_cases h : observed = target
  · simp [feePolynomial, h, monomialValue]
    ring
  · simp [feePolynomial, h, monomialValue]

/-- A four-point test, possibly weight-marked, times the centered fee
vanishes on a product sampling law with the designated fee. -/
theorem disjoint_scalar_row_zero {A B : Type*} [Fintype A] [Fintype B]
    (μ flag : A → ℝ) (ν fee : B → ℝ) (num den : ℝ)
    (hν : ∑ b, ν b = 1) (hfee : den * expect ν fee = num) :
    expect (productWeight μ ν)
      (fun p => flag p.1 * (den * fee p.2 - num)) = 0 := by
  have hn : expect ν (fun _ => (1 : ℝ)) = 1 := by simpa [expect] using hν
  calc
    _ = expect μ flag * expect ν (fun b => den * fee b - num) := by
      exact expect_product μ flag ν (fun b => den * fee b - num)
    _ = 0 := by
      have hsub : (fun b => den * fee b - num) =
          (fun b => den * fee b + (-num) * (1 : ℝ)) := by funext b; ring
      rw [hsub, expect_linear, hn, hfee]
      ring

end Jacobson.Certificate.Cost



import Jacobson.CertificateLocal
import Jacobson.CertificateRootedGram
import Jacobson.CertificateCost

namespace Jacobson.Certificate.Flags

open Projected Orbits Local PackedGram
open scoped BigOperators

inductive RootSize | zero | two | four
  deriving DecidableEq, Repr

def RootSize.root : RootSize → Nat
  | .zero => 0
  | .two => 2
  | .four => 4

def RootSize.attachment : RootSize → Nat
  | .zero => 3
  | .two => 2
  | .four => 1

def RootSize.rootEdges (r : RootSize) : List Nat :=
  (Cost.pairs r.root).map fun (a,b) => edgeIndex a b

def RootSize.attachmentPairs (r : RootSize) : List (Nat × Nat) :=
  (Cost.pairs (r.root + r.attachment)).filter fun (_,v) => r.root ≤ v

def RootSize.sideVertex (r : RootSize) (right : Bool) (v : Nat) : Nat :=
  if right && r.root ≤ v then v + r.attachment else v

def RootSize.attachmentEdges (r : RootSize) (right : Bool) : List Nat :=
  r.attachmentPairs.map fun (a,b) => edgeIndex (r.sideVertex right a) (r.sideVertex right b)

structure Scheme where
  size : RootSize
  marked : Bool
  indices : Array Nat

def Scheme.markerEdges (scheme : Scheme) (right : Bool) : List Nat :=
  if scheme.marked then scheme.size.attachmentEdges right ++ scheme.size.rootEdges else []

def Scheme.flagIndex (scheme : Scheme) (attachmentMask marking : Nat) : Nat :=
  scheme.indices[attachmentMask * ((scheme.markerEdges false).length + 1) + marking]?.getD 0

abbrev Feature (dimension : Nat) := Fin dimension × Monomial

def Scheme.flagFeatures (scheme : Scheme) (dimension hostMask : Nat) (right : Bool) :
    List (Feature dimension) :=
  let attachmentMask := Cost.extractMask hostMask (scheme.size.attachmentEdges right)
  let marked := [] :: ((scheme.markerEdges right).map fun edge => [edge])
  (marked.zipIdx).filterMap fun (monomial, markIdx) =>
    let flag := scheme.flagIndex attachmentMask markIdx
    if valid : flag < dimension then some (⟨flag, valid⟩, monomial) else none

inductive RootFactor where
  | plain
  | weight (edge : Nat)
  | gap (edge : Nat)
  | triangle (index : Nat)
  deriving DecidableEq, Repr

def rootTriangles (size : RootSize) : List (Nat × Nat × Nat) :=
  ((List.range size.root).flatMap fun a =>
    ((List.range size.root).filter (a < ·)).flatMap fun b =>
      ((List.range size.root).filter (b < ·)).map fun c =>
        (edgeIndex a b, edgeIndex a c, edgeIndex b c))

def RootFactor.poly (factor : RootFactor) (size : RootSize) : SparsePolynomial :=
  match factor with
  | .plain => [([], 1)]
  | .weight i => edgeVariable (size.rootEdges[i]?.getD 0)
  | .gap i => complement (size.rootEdges[i]?.getD 0)
  | .triangle i =>
    match (rootTriangles size)[i]? with
    | some edges => Projected.triangle edges
    | none => []

structure Family where
  scheme : Scheme
  rootMask : Nat
  factor : RootFactor
  dimension : Nat
  values : Array Int

def Family.applies (family : Family) (hostMask : Nat) : Bool :=
  Cost.extractMask hostMask family.scheme.size.rootEdges == family.rootMask

def featureValue (weight : Nat → Real) (index : Fin n) : List (Feature n) → Real
  | [] => 0
  | (flag,monomial) :: rest =>
      (if flag = index then monomialValue weight monomial else 0) + featureValue weight index rest

private theorem weighted_feature_sum (weight : Nat → Real) (coefficient : Fin n → Real)
    (features : List (Feature n)) :
    ∑ flag : Fin n, coefficient flag * featureValue weight flag features =
      (features.map fun (flag,monomial) => coefficient flag * monomialValue weight monomial).sum := by
  classical
  induction features with
  | nil => simp [featureValue]
  | cons head tail ih =>
    obtain ⟨head, monomial⟩ := head
    simp only [featureValue, mul_add, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    simp [mul_ite]

def pairTerms (matrix : Array Int) (left right : List (Feature n)) : SparsePolynomial :=
  right.flatMap fun (j,r) =>
    left.map fun (i,l) =>
      (sortMonomial (l ++ r), matrix[n * j.val + i.val]?.getD 0)

private theorem value_pairTerms_one (matrix : Array Int) (weight : Nat → Real)
    (left : List (Feature n)) (j : Fin n) (r : Monomial) :
    polynomialValue weight (pairTerms matrix left [(j,r)]) =
      (∑ i : Fin n, (matrix[n * j.val + i.val]?.getD 0 : Real) * featureValue weight i left) *
        monomialValue weight r := by
  rw [weighted_feature_sum]
  induction left with
  | nil => simp [pairTerms]
  | cons head tail ih =>
    obtain ⟨i,l⟩ := head
    change polynomialValue weight ((sortMonomial (l ++ r), matrix[n * j.val + i.val]?.getD 0) ::
      pairTerms matrix tail [(j,r)]) = _
    rw [polynomialValue_cons, ih, monomialValue_sort]
    rw [show monomialValue weight (l ++ r) = monomialValue weight l * monomialValue weight r by
      simp [monomialValue]]
    simp only [List.map_cons, List.sum_cons, add_mul, mul_assoc]

theorem value_pairTerms (matrix : Array Int) (weight : Nat → Real)
    (left right : List (Feature n)) :
    polynomialValue weight (pairTerms matrix left right) =
      ∑ j : Fin n, ∑ i : Fin n,
        (matrix[n * j.val + i.val]?.getD 0 : Real) *
          (featureValue weight i left * featureValue weight j right) := by
  let coeff (j : Fin n) : Real :=
    ∑ i : Fin n, (matrix[n * j.val + i.val]?.getD 0 : Real) * featureValue weight i left
  have partition (r : List (Feature n)) :
      polynomialValue weight (pairTerms matrix left r) =
        (r.map fun (j,m) => coeff j * monomialValue weight m).sum := by
    induction r with
    | nil => rfl
    | cons hd tl ih =>
      obtain ⟨j,m⟩ := hd
      have split : pairTerms matrix left ((j,m) :: tl) =
          pairTerms matrix left [(j,m)] ++ pairTerms matrix left tl := by
        simp [pairTerms]
      rw [split, polynomialValue_append, value_pairTerms_one, ih]
      rfl
  rw [partition, ← weighted_feature_sum weight coeff right]
  simp only [coeff, Finset.sum_mul, mul_assoc]

def Family.polynomial (family : Family) (hostMask : Nat) : SparsePolynomial :=
  if family.applies hostMask then
    scalePolynomial (-1) <|
      mulPolynomial (family.factor.poly family.scheme.size)
        (pairTerms family.values (family.scheme.flagFeatures family.dimension hostMask false)
          (family.scheme.flagFeatures family.dimension hostMask true))
  else []

def rootedPolynomial (families : List Family) (hostMask : Nat) : SparsePolynomial :=
  families.flatMap fun family => family.polynomial hostMask

theorem Family.polynomial_value (family : Family) (hostMask : Nat) (weight : Nat → Real) :
    polynomialValue weight (family.polynomial hostMask) =
      if family.applies hostMask then
        -(polynomialValue weight (family.factor.poly family.scheme.size) *
          RootedGram.pairScore family.dimension family.values.toList
            (fun i right => featureValue weight i
              (family.scheme.flagFeatures family.dimension hostMask right)) (false,true))
      else 0 := by
  by_cases h : family.applies hostMask
  · simp only [Family.polynomial, if_pos h, polynomialValue_scale, polynomialValue_mul,
      value_pairTerms, RootedGram.pairScore, Array.getElem?_toList]
    norm_num
  · simp [Family.polynomial, h]

end Jacobson.Certificate.Flags

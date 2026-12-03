import Jacobson.CertificateGramEncodedSource
import Jacobson.CertificateGramSliceLookup
import Jacobson.CertificateFlagMatrixAccess
import Jacobson.CertificateFlagOrientedIntegral

/-! Packed matrix cache lookups and their relationship to the actual rooted
polynomial. The check can evaluate a single requested digit of a verified
matrix slice without constructing the full matrix at each flag product. -/
namespace Jacobson.Certificate.Flags

open Orbits Local PackedGram

structure FamilyLookup where
  family : Family
  entry : Fin family.dimension → Fin family.dimension → Int
  correct : ∀ i j, family.values[family.dimension * j.val + i.val]?.getD 0 = entry i j

def FamilyLookup.fromPacked (family : Family) (base : Nat) (table : SliceTable)
    (checked : family.values.toList = table.coefficients base family.dimension) : FamilyLookup where
  family := family
  entry i j := table.getDigit base family.dimension (family.dimension * j.val + i.val)
  correct i j := by
    rw [← Array.getElem?_toList, checked, SliceTable.getDigit_eq]

def FamilyLookup.fromBitPacked (family : Family) (width : Nat) (table : SliceTable)
    (checked : family.values.toList = table.coefficients (2 ^ width) family.dimension) : FamilyLookup where
  family := family
  entry i j := table.getBitDigit width family.dimension (family.dimension * j.val + i.val)
  correct i j := by
    rw [← Array.getElem?_toList, checked, SliceTable.getDigit_eq, SliceTable.getBitDigit_eq]

def FamilyLookup.polynomial (lookup : FamilyLookup) (mask : Nat) : SparsePolynomial :=
  lookup.family.polynomialBy lookup.entry mask

theorem FamilyLookup.polynomial_eq (lookup : FamilyLookup) (mask : Nat) :
    lookup.family.polynomial mask = lookup.polynomial mask :=
  lookup.family.polynomial_eq_by lookup.entry mask fun a _ b _ => lookup.correct a.1 b.1

def cachedRootedPolynomial (lookups : List FamilyLookup) (mask : Nat) : SparsePolynomial :=
  lookups.flatMap fun lookup => lookup.polynomial mask

theorem cachedRootedPolynomial_eq (lookups : List FamilyLookup) (mask : Nat) :
    rootedPolynomial (lookups.map FamilyLookup.family) mask = cachedRootedPolynomial lookups mask := by
  induction lookups with
  | nil => rfl
  | cons head tail ih =>
    change head.family.polynomial mask ++ rootedPolynomial (tail.map FamilyLookup.family) mask =
      head.polynomial mask ++ cachedRootedPolynomial tail mask
    rw [head.polynomial_eq mask, ih]

def cachedHostPolynomial (lookups : List FamilyLookup) (mask : Nat) : SparsePolynomial :=
  compactSum 10 (allPoses.map fun pose => normalizedPolynomial
    (relabelPolynomial pose (cachedRootedPolynomial lookups (Cost.extractMask mask pose.edges.toList))))

theorem cachedHostPolynomial_eq (lookups : List FamilyLookup) (mask : Nat) :
    rootedHostPolynomialCompact (lookups.map FamilyLookup.family) mask = cachedHostPolynomial lookups mask := by
  simp only [rootedHostPolynomialCompact, cachedHostPolynomial, cachedRootedPolynomial_eq]

end Jacobson.Certificate.Flags

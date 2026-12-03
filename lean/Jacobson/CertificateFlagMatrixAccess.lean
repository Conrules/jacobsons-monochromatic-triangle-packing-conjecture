import Jacobson.CertificateFlagFormula
import Jacobson.CertificatePackedGramPSD

namespace Jacobson.Certificate.PackedGram

def rankEntry (rows : List RankVector) (i j : Nat) : Int :=
  (rows.map fun row => (row.multiplier : Int) *
    (row.vector[j]?.getD 0 * row.vector[i]?.getD 0)).sum

theorem rankEntry_eq (dimension : Nat) (rows : List RankVector)
    (shape : ∀ row ∈ rows, row.vector.length = dimension) (i j : Fin dimension) :
    (sumCoefficients (dimension * dimension) (rows.map (RankVector.slice 0 dimension))).toArray[
        dimension * j.val + i.val]?.getD 0 = rankEntry rows i.val j.val := by
  rw [List.getElem?_toArray, sumCoefficients_entry dimension dimension i.val j.val _
    (fun term hterm => ?_) i.isLt j.isLt, Option.getD_some]
  · unfold rankEntry
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro row belongs
    simp [RankTerm.entry, RankVector.slice, ← shape row belongs]
  · obtain ⟨row, belongs, rfl⟩ := List.mem_map.mp hterm
    simp [RankTerm.shape, RankVector.slice, ← shape row belongs]

end Jacobson.Certificate.PackedGram

namespace Jacobson.Certificate.Flags

def pairTermsBy (entry : Fin n → Fin n → Int) (left right : List (Feature n)) : SparsePolynomial :=
  right.flatMap fun (j,r) =>
    left.map fun (i,l) => (sortMonomial (l ++ r), entry i j)

theorem pairTerms_eq_by (matrix : Array Int) (entry : Fin n → Fin n → Int)
    (left right : List (Feature n))
    (agreement : ∀ a ∈ left, ∀ b ∈ right,
      matrix[n * b.1.val + a.1.val]?.getD 0 = entry a.1 b.1) :
    pairTerms matrix left right = pairTermsBy entry left right := by
  unfold pairTerms pairTermsBy
  apply List.flatMap_congr
  intro b hb
  obtain ⟨j,r⟩ := b
  apply List.map_congr_left
  intro a ha
  obtain ⟨i,l⟩ := a
  simp only [agreement (i,l) ha (j,r) hb]

def Family.polynomialBy (family : Family) (entry : Fin family.dimension → Fin family.dimension → Int)
    (hostMask : Nat) : SparsePolynomial :=
  if family.applies hostMask then
    scalePolynomial (-1) <|
      mulPolynomial (family.factor.poly family.scheme.size)
        (pairTermsBy entry (family.scheme.flagFeatures family.dimension hostMask false)
          (family.scheme.flagFeatures family.dimension hostMask true))
  else []

theorem Family.polynomial_eq_by (family : Family)
    (entry : Fin family.dimension → Fin family.dimension → Int) (hostMask : Nat)
    (agreement : ∀ a ∈ family.scheme.flagFeatures family.dimension hostMask false,
      ∀ b ∈ family.scheme.flagFeatures family.dimension hostMask true,
        family.values[family.dimension * b.1.val + a.1.val]?.getD 0 = entry a.1 b.1) :
    family.polynomial hostMask = family.polynomialBy entry hostMask := by
  rw [Family.polynomial, Family.polynomialBy, pairTerms_eq_by _ _ _ _ agreement]

end Jacobson.Certificate.Flags

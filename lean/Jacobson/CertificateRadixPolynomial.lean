import Jacobson.CertificateOrbits

namespace Jacobson.Certificate

/-- Position key for the degree-at-most-three monomials used by the
six-point certificate. Equal keys are still checked by the full monomial. -/
private def radixMonomial (m : Monomial) : Nat :=
  m.foldl (fun key e => 16 * key + e + 1) 0

private def mergeAdjacentTerms : SparsePolynomial → SparsePolynomial
  | [] => []
  | (m,c) :: rest =>
    match mergeAdjacentTerms rest with
    | [] => [(m,c)]
    | (n,d) :: tail =>
      if m == n then (m,c+d) :: tail else (m,c) :: (n,d) :: tail

private theorem mergeAdjacentTerms_value (weight : Nat → Real) (p : SparsePolynomial) :
    polynomialValue weight (mergeAdjacentTerms p) = polynomialValue weight p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨m,c⟩ := hd
    rw [mergeAdjacentTerms]
    cases hs : mergeAdjacentTerms tl with
    | nil =>
      rw [hs] at ih
      simp only [polynomialValue_cons, polynomialValue_nil] at ih ⊢
      rw [← ih]
    | cons head tail =>
      obtain ⟨n,d⟩ := head
      rw [hs] at ih
      by_cases he : m = n
      · subst n
        simp only [beq_self_eq_true, ↓reduceIte, polynomialValue_cons, Int.cast_add] at ⊢ ih
        rw [← ih]
        ring
      · have hb : (m == n) = false := beq_eq_false_iff_ne.mpr he
        simp only [hb, Bool.false_eq_true, ↓reduceIte, polynomialValue_cons] at ⊢ ih
        rw [← ih]

def radixPolynomial (p : SparsePolynomial) : SparsePolynomial :=
  (mergeAdjacentTerms (Orbits.radixSortBy (radixMonomial ∘ Prod.fst) 12 p)).filter
    fun term => term.2 != 0

@[simp] theorem radixPolynomial_value (weight : Nat → Real) (p : SparsePolynomial) :
    polynomialValue weight (radixPolynomial p) = polynomialValue weight p := by
  rw [radixPolynomial, polynomialValue_removeZeros, mergeAdjacentTerms_value]
  exact ((Orbits.radixSortBy_perm (radixMonomial ∘ Prod.fst) 12 p).map _).sum_eq

private def mergeRadixAux : Nat → SparsePolynomial → SparsePolynomial → SparsePolynomial
  | 0, p, q => p ++ q
  | _+1, [], q => q
  | _+1, p, [] => p
  | fuel+1, (m,c)::xs, (n,d)::ys =>
    if m == n then (m,c+d) :: mergeRadixAux fuel xs ys
    else if radixMonomial m ≤ radixMonomial n then
      (m,c) :: mergeRadixAux fuel xs ((n,d)::ys)
    else (n,d) :: mergeRadixAux fuel ((m,c)::xs) ys

private theorem mergeRadixAux_value (weight : Nat → Real) (fuel : Nat) (p q : SparsePolynomial) :
    polynomialValue weight (mergeRadixAux fuel p q) = polynomialValue weight p + polynomialValue weight q := by
  induction fuel generalizing p q with
  | zero => exact polynomialValue_append _ _ _
  | succ fuel ih =>
    cases p with
    | nil => simp [mergeRadixAux]
    | cons head xs =>
      cases q with
      | nil => simp [mergeRadixAux]
      | cons tail ys =>
        obtain ⟨m,c⟩ := head
        obtain ⟨n,d⟩ := tail
        rw [mergeRadixAux]
        split
        · rename_i h
          have he := beq_iff_eq.mp h
          subst n
          simp only [polynomialValue_cons, ih, Int.cast_add]
          ring
        · split <;> simp only [polynomialValue_cons, ih] <;> ring

private def mergeRadix (p q : SparsePolynomial) : SparsePolynomial :=
  mergeRadixAux (p.length + q.length) p q

private theorem mergeRadix_value (weight : Nat → Real) (p q : SparsePolynomial) :
    polynomialValue weight (mergeRadix p q) = polynomialValue weight p + polynomialValue weight q :=
  mergeRadixAux_value _ _ _ _

private def radixPairing : List SparsePolynomial → List SparsePolynomial
  | [] => []
  | [a] => [a]
  | a :: b :: rest => mergeRadix a b :: radixPairing rest

private theorem radixPairing_value (weight : Nat → Real) : ∀ ps,
    ((radixPairing ps).map (polynomialValue weight)).sum =
      (ps.map (polynomialValue weight)).sum
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest => by
    simp only [radixPairing, List.map_cons, List.sum_cons, mergeRadix_value,
      radixPairing_value weight rest, add_assoc]

def radixSum : Nat → List SparsePolynomial → SparsePolynomial
  | 0, ps => ps.flatten
  | n+1, ps => radixSum n (radixPairing ps)

theorem radixSum_value (weight : Nat → Real) (n : Nat) (ps : List SparsePolynomial) :
    polynomialValue weight (radixSum n ps) = (ps.map (polynomialValue weight)).sum := by
  induction n generalizing ps with
  | zero =>
    induction ps with
    | nil => rfl
    | cons hd tl ih =>
      simp only [radixSum, List.flatten_cons, polynomialValue_append, List.map_cons, List.sum_cons] at ⊢ ih
      rw [ih]
  | succ n ih => rw [radixSum, ih, radixPairing_value]

def matchesRadix (p q : SparsePolynomial) : Bool := radixPolynomial p == radixPolynomial q

theorem polynomialValue_eq_of_matchesRadix (weight : Nat → Real)
    {p q : SparsePolynomial} (checked : matchesRadix p q = true) :
    polynomialValue weight p = polynomialValue weight q := by
  have eq : radixPolynomial p = radixPolynomial q := beq_iff_eq.mp checked
  simpa only [radixPolynomial_value] using congrArg (polynomialValue weight) eq

end Jacobson.Certificate

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Dedup
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace Jacobson.Certificate

abbrev Monomial := List Nat
abbrev SparsePolynomial := List (Monomial × Int)

def monomialValue (weight : Nat → Real) (monomial : Monomial) : Real :=
  (monomial.map weight).prod

def polynomialValue (weight : Nat → Real) (polynomial : SparsePolynomial) : Real :=
  (polynomial.map fun (m, c) => (c : Real) * monomialValue weight m).sum

@[simp] theorem polynomialValue_nil (weight : Nat → Real) :
    polynomialValue weight [] = 0 := rfl

@[simp] theorem polynomialValue_cons (weight : Nat → Real) (m : Monomial)
    (c : Int) (p : SparsePolynomial) :
    polynomialValue weight ((m, c) :: p) =
      (c : Real) * monomialValue weight m + polynomialValue weight p := rfl

@[simp] theorem polynomialValue_append (weight : Nat → Real) (p q : SparsePolynomial) :
    polynomialValue weight (p ++ q) = polynomialValue weight p + polynomialValue weight q := by
  simp [polynomialValue]

def scalePolynomial (coefficient : Int) (polynomial : SparsePolynomial) : SparsePolynomial :=
  polynomial.map fun (m, c) => (m, coefficient * c)

@[simp] theorem polynomialValue_scale (weight : Nat → Real) (coefficient : Int)
    (polynomial : SparsePolynomial) :
    polynomialValue weight (scalePolynomial coefficient polynomial) =
      (coefficient : Real) * polynomialValue weight polynomial := by
  induction polynomial with
  | nil => simp [scalePolynomial]
  | cons term rest ih =>
    cases term with
    | mk m c =>
      change polynomialValue weight ((m, coefficient * c) :: scalePolynomial coefficient rest) =
        (coefficient : Real) * polynomialValue weight ((m, c) :: rest)
      rw [polynomialValue_cons, ih, polynomialValue_cons, Int.cast_mul]
      ring

def insertVariable (e : Nat) : Monomial → Monomial
  | [] => [e]
  | head :: tail =>
    if e ≤ head then e :: head :: tail else head :: insertVariable e tail

theorem insertVariable_perm (e : Nat) (m : Monomial) :
    (insertVariable e m).Perm (e :: m) := by
  induction m with
  | nil => exact List.Perm.refl _
  | cons head tail ih =>
    unfold insertVariable
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons head ih).trans (List.Perm.swap e head tail)

def sortMonomial (m : Monomial) : Monomial := m.foldr insertVariable []

theorem sortMonomial_perm (m : Monomial) : (sortMonomial m).Perm m := by
  induction m with
  | nil => exact List.Perm.refl _
  | cons head tail ih =>
    exact (insertVariable_perm head (sortMonomial tail)).trans (List.Perm.cons head ih)

@[simp] theorem monomialValue_sort (weight : Nat → Real) (m : Monomial) :
    monomialValue weight (sortMonomial m) = monomialValue weight m :=
  ((sortMonomial_perm m).map weight).prod_eq

def mulTerm (term : Monomial × Int) (polynomial : SparsePolynomial) : SparsePolynomial :=
  polynomial.map fun (m, c) => (sortMonomial (term.1 ++ m), term.2 * c)

theorem polynomialValue_mulTerm (weight : Nat → Real) (term : Monomial × Int)
    (polynomial : SparsePolynomial) :
    polynomialValue weight (mulTerm term polynomial) =
      ((term.2 : Real) * monomialValue weight term.1) * polynomialValue weight polynomial := by
  induction polynomial with
  | nil => simp [mulTerm]
  | cons head tail ih =>
    cases head with
    | mk m c =>
      change polynomialValue weight
          ((sortMonomial (term.1 ++ m), term.2 * c) :: mulTerm term tail) =
        ((term.2 : Real) * monomialValue weight term.1) * polynomialValue weight ((m, c) :: tail)
      rw [polynomialValue_cons, polynomialValue_cons, ih, Int.cast_mul, monomialValue_sort]
      simp only [monomialValue, List.map_append, List.prod_append]
      ring

def mulPolynomial (p q : SparsePolynomial) : SparsePolynomial :=
  p.flatMap fun term => mulTerm term q

@[simp] theorem polynomialValue_mul (weight : Nat → Real) (p q : SparsePolynomial) :
    polynomialValue weight (mulPolynomial p q) =
      polynomialValue weight p * polynomialValue weight q := by
  induction p with
  | nil => simp [mulPolynomial]
  | cons term rest ih =>
    cases term with
    | mk m c =>
      change polynomialValue weight (mulTerm (m, c) q ++ mulPolynomial rest q) = _
      rw [polynomialValue_append, polynomialValue_mulTerm, ih, polynomialValue_cons, add_mul]

def coefficientAt (p : SparsePolynomial) (m : Monomial) : Int :=
  (p.map fun term => if term.1 = m then term.2 else 0).sum

theorem polynomialValue_partition (weight : Nat → Real) (p : SparsePolynomial)
    (basis : Finset Monomial) (covers : ∀ term ∈ p, term.1 ∈ basis) :
    polynomialValue weight p =
      ∑ m ∈ basis, (coefficientAt p m : Real) * monomialValue weight m := by
  induction p with
  | nil => simp [coefficientAt]
  | cons term rest ih =>
    cases term with
    | mk m c =>
      have hm : m ∈ basis := covers (m, c) (List.mem_cons_self)
      have hrest : ∀ term ∈ rest, term.1 ∈ basis := fun term h =>
        covers term (List.mem_cons_of_mem _ h)
      rw [polynomialValue_cons, ih hrest]
      simp only [coefficientAt, List.map_cons, List.sum_cons, Int.cast_add, add_mul,
        Finset.sum_add_distrib]
      congr 1
      simp [apply_ite, hm]

def monomials (p : SparsePolynomial) : List Monomial :=
  (p.map Prod.fst).dedup

theorem mem_monomials {p : SparsePolynomial} {m : Monomial} :
    m ∈ monomials p ↔ ∃ term ∈ p, term.1 = m := by
  simp only [monomials, List.mem_dedup, List.mem_map]

theorem monomials_nodup (p : SparsePolynomial) : (monomials p).Nodup :=
  List.nodup_dedup _

def collectPolynomial (p : SparsePolynomial) : SparsePolynomial :=
  (monomials p).map fun m => (m, coefficientAt p m)

@[simp] theorem polynomialValue_collect (weight : Nat → Real) (p : SparsePolynomial) :
    polynomialValue weight (collectPolynomial p) = polynomialValue weight p := by
  classical
  rw [polynomialValue_partition weight p (monomials p).toFinset]
  · simp only [polynomialValue, collectPolynomial, List.map_map]
    rw [List.sum_toFinset _ (monomials_nodup p)]
    rfl
  · intro term hterm
    exact List.mem_toFinset.mpr (mem_monomials.mpr ⟨term, hterm, rfl⟩)

theorem monomialValue_box (weight : Nat → Real)
    (weightBox : ∀ e, 0 ≤ weight e ∧ weight e ≤ 1) (m : Monomial) :
    0 ≤ monomialValue weight m ∧ monomialValue weight m ≤ 1 := by
  induction m with
  | nil => simp [monomialValue]
  | cons e rest ih =>
    change 0 ≤ weight e * monomialValue weight rest ∧
      weight e * monomialValue weight rest ≤ 1
    constructor
    · exact mul_nonneg (weightBox e).1 ih.1
    · simpa only [one_mul] using mul_le_mul (weightBox e).2 ih.2 ih.1 zero_le_one

theorem polynomialValue_le (weight : Nat → Real) (p q : SparsePolynomial)
    (hnonneg : ∀ m, 0 ≤ monomialValue weight m)
    (hcoeff : ∀ m, coefficientAt p m ≤ coefficientAt q m) :
    polynomialValue weight p ≤ polynomialValue weight q := by
  classical
  let basis := (monomials (p ++ q)).toFinset
  have hp : ∀ term ∈ p, term.1 ∈ basis := fun term hterm =>
    List.mem_toFinset.mpr (mem_monomials.mpr ⟨term, List.mem_append_left _ hterm, rfl⟩)
  have hq : ∀ term ∈ q, term.1 ∈ basis := fun term hterm =>
    List.mem_toFinset.mpr (mem_monomials.mpr ⟨term, List.mem_append_right _ hterm, rfl⟩)
  rw [polynomialValue_partition weight p basis hp, polynomialValue_partition weight q basis hq]
  apply Finset.sum_le_sum
  intro m _
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcoeff m) (hnonneg m)

def matchesCoefficients (p q : SparsePolynomial) : Bool :=
  (monomials (p ++ q)).all fun m => coefficientAt p m == coefficientAt q m

theorem coefficientAt_zero_of_absent (p : SparsePolynomial) (m : Monomial)
    (absent : m ∉ monomials p) : coefficientAt p m = 0 := by
  induction p with
  | nil => rfl
  | cons term rest ih =>
    have hterm : term.1 ≠ m := fun h =>
      absent (mem_monomials.mpr ⟨term, List.mem_cons_self, h⟩)
    have hrest : m ∉ monomials rest := fun h => by
      obtain ⟨other, hm, heq⟩ := mem_monomials.mp h
      exact absent (mem_monomials.mpr ⟨other, List.mem_cons_of_mem _ hm, heq⟩)
    simp only [coefficientAt, List.map_cons, List.sum_cons, hterm, if_false, zero_add]
    exact ih hrest

theorem coefficientAt_eq_of_matches {p q : SparsePolynomial}
    (checked : matchesCoefficients p q = true) (m : Monomial) :
    coefficientAt p m = coefficientAt q m := by
  by_cases occurs : m ∈ monomials (p ++ q)
  · have h := List.all_eq_true.mp checked m occurs
    exact beq_iff_eq.mp h
  · have hp : m ∉ monomials p := fun h => by
      obtain ⟨term, ht, ht'⟩ := mem_monomials.mp h
      exact occurs (mem_monomials.mpr ⟨term, List.mem_append_left _ ht, ht'⟩)
    have hq : m ∉ monomials q := fun h => by
      obtain ⟨term, ht, ht'⟩ := mem_monomials.mp h
      exact occurs (mem_monomials.mpr ⟨term, List.mem_append_right _ ht, ht'⟩)
    rw [coefficientAt_zero_of_absent p m hp, coefficientAt_zero_of_absent q m hq]

theorem polynomialValue_eq_of_matches (weight : Nat → Real)
    {p q : SparsePolynomial} (checked : matchesCoefficients p q = true)
    (hnonneg : ∀ m, 0 ≤ monomialValue weight m) :
    polynomialValue weight p = polynomialValue weight q := by
  apply le_antisymm
  · exact polynomialValue_le weight p q hnonneg fun m =>
      (coefficientAt_eq_of_matches checked m).le
  · exact polynomialValue_le weight q p hnonneg fun m =>
      (coefficientAt_eq_of_matches checked m).ge

private def addTerm (term : Monomial × Int) : SparsePolynomial → SparsePolynomial
  | [] => [term]
  | hd :: tail =>
    if term.1 = hd.1 then (hd.1, term.2 + hd.2) :: tail else hd :: addTerm term tail

private theorem polynomialValue_addTerm (weight : Nat → Real) (term : Monomial × Int)
    (terms : SparsePolynomial) :
    polynomialValue weight (addTerm term terms) =
      (term.2 : Real) * monomialValue weight term.1 + polynomialValue weight terms := by
  rcases term with ⟨m, c⟩
  induction terms with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨n, d⟩
    simp only [addTerm, polynomialValue_cons]
    split
    · rename_i eq
      change m = n at eq
      subst n
      simp only [polynomialValue_cons, Int.cast_add, add_mul, add_assoc]
    · simp only [polynomialValue_cons, ih]
      ring

private inductive PolynomialTrie where
  | empty
  | node (terms : SparsePolynomial) (zero one : PolynomialTrie)

private def PolynomialTrie.add (term : Monomial × Int) :
    List Bool → PolynomialTrie → PolynomialTrie
  | [], .empty => .node [term] .empty .empty
  | [], .node terms zero one => .node (addTerm term terms) zero one
  | false :: tail, .empty => .node [] (add term tail .empty) .empty
  | true :: tail, .empty => .node [] .empty (add term tail .empty)
  | false :: tail, .node terms zero one => .node terms (add term tail zero) one
  | true :: tail, .node terms zero one => .node terms zero (add term tail one)

private def PolynomialTrie.flatten : PolynomialTrie → SparsePolynomial
  | .empty => []
  | .node terms zero one => terms ++ zero.flatten ++ one.flatten

private theorem PolynomialTrie.value_add (weight : Nat → Real) (term : Monomial × Int)
    (key : List Bool) (trie : PolynomialTrie) :
    polynomialValue weight (trie.add term key).flatten =
      (term.2 : Real) * monomialValue weight term.1 + polynomialValue weight trie.flatten := by
  rcases term with ⟨m, c⟩
  induction key generalizing trie with
  | nil =>
    cases trie <;> simp [PolynomialTrie.add, PolynomialTrie.flatten,
      polynomialValue_addTerm, add_assoc]
  | cons b tail ih =>
    cases b <;> cases trie <;>
      simp [PolynomialTrie.add, PolynomialTrie.flatten, ih] <;> ring

private def monomialKey (m : Monomial) : List Bool :=
  m.flatMap fun e => [e.testBit 3, e.testBit 2, e.testBit 1, e.testBit 0]

private def toTrie : SparsePolynomial → PolynomialTrie
  | [] => .empty
  | term :: rest => (toTrie rest).add term (monomialKey term.1)

/-- Combine terms in a binary trie. A leaf still compares complete
monomials, so arbitrary variable indices may share a key safely. -/
def collectFast (p : SparsePolynomial) : SparsePolynomial :=
  (toTrie p).flatten

@[simp] theorem polynomialValue_collectFast (weight : Nat → Real) (p : SparsePolynomial) :
    polynomialValue weight (collectFast p) = polynomialValue weight p := by
  induction p with
  | nil => rfl
  | cons term rest ih =>
    rcases term with ⟨m, c⟩
    change polynomialValue weight ((toTrie rest).add (m, c) (monomialKey m)).flatten = _
    rw [PolynomialTrie.value_add, polynomialValue_cons]
    exact congrArg ((c : Real) * monomialValue weight m + ·) ih

def normalizedPolynomial (p : SparsePolynomial) : SparsePolynomial :=
  (collectFast p).filter fun term => term.2 != 0

@[simp] theorem polynomialValue_removeZeros (weight : Nat → Real) (p : SparsePolynomial) :
    polynomialValue weight (p.filter fun term => term.2 != 0) = polynomialValue weight p := by
  induction p with
  | nil => rfl
  | cons term rest ih =>
    rcases term with ⟨m, c⟩
    by_cases h : c = 0
    · simp [h, ih]
    · simp [h, ih]

@[simp] theorem polynomialValue_normalized (weight : Nat → Real) (p : SparsePolynomial) :
    polynomialValue weight (normalizedPolynomial p) = polynomialValue weight p := by
  simp [normalizedPolynomial]

def matchesFast (p q : SparsePolynomial) : Bool :=
  normalizedPolynomial p == normalizedPolynomial q

theorem polynomialValue_eq_of_matchesFast (weight : Nat → Real)
    {p q : SparsePolynomial} (checked : matchesFast p q = true) :
    polynomialValue weight p = polynomialValue weight q := by
  have hpq : normalizedPolynomial p = normalizedPolynomial q := beq_iff_eq.mp checked
  simpa only [polynomialValue_normalized] using congrArg (polynomialValue weight) hpq

end Jacobson.Certificate

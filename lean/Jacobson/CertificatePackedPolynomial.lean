import Jacobson.CertificatePolynomial
import Jacobson.CertificatePackedGramPSD
import Jacobson.CertificatePackedKernel

/-! Compare quadratic certificate polynomials by encoding their coefficients
in signed power-of-two lanes, using linear traversals of the term lists. -/

namespace Jacobson.Certificate.PackedPolynomial

open PackedGram
open scoped BigOperators

private def slotCount : Nat := coefficientSlots

private theorem legal_slot {m : Monomial} (h : legalMonomial m = true) : slot m < slotCount :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

private theorem legal_decode {m : Monomial} (h : legalMonomial m = true) :
    slotMonomial (slot m) = m :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2

private def oneHot (index : Nat) : List Int :=
  List.replicate index 0 ++ 1 :: List.replicate (slotCount - (index+1)) 0

private theorem oneHot_length (index : Nat) (bound : index < slotCount) :
    (oneHot index).length = slotCount := by
  simp only [oneHot,List.length_append,List.length_replicate,List.length_cons]
  omega

private theorem oneHot_entry (k i : Nat) :
    (oneHot k)[i]?.getD 0 = if i = k then 1 else 0 := by
  rcases lt_trichotomy i k with hi | rfl | hi
  · have hp : i < (List.replicate k (0:Int)).length := by simpa using hi
    simp [oneHot,List.getElem?_append_left hp,List.getElem?_replicate_of_lt hi,hi.ne]
  · simp [oneHot]
  · have hp : (List.replicate k (0:Int)).length ≤ i := by simpa using hi.le
    rw [oneHot,List.getElem?_append_right hp,List.length_replicate]
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hi).ne'
    rw [hj,List.getElem?_cons_succ,List.getElem?_replicate]
    split <;> simp [hi.ne']

private theorem maxAbs_le_of_mem_le (xs : List Int) (bound : Int) (nonneg : 0 ≤ bound)
    (h : ∀ x ∈ xs, |x| ≤ bound) :
    maxAbs xs ≤ bound := by
  induction xs with
  | nil => exact nonneg
  | cons head tail ih =>
    exact max_le (h head List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem oneHot_bound (k : Nat) : maxAbs (oneHot k) ≤ 1 := by
  apply maxAbs_le_of_mem_le _ _ (by norm_num)
  intro x hx
  rw [oneHot,List.mem_append,List.mem_cons] at hx
  rcases hx with hz | rfl | hz
  · simp [List.eq_of_mem_replicate hz]
  · norm_num
  · simp [List.eq_of_mem_replicate hz]

private def asRank (t : Monomial × Int) : RankTerm :=
  ⟨t.2,oneHot (slot t.1),[1]⟩

private theorem asRank_shape (t : Monomial × Int) (legal : legalMonomial t.1 = true) :
    (asRank t).shape slotCount 1 = true := by
  simp [asRank, RankTerm.shape, oneHot_length _ (legal_slot legal)]

private theorem rankShapes (p : SparsePolynomial) (valid : legal p = true) :
    ∀ r ∈ p.map asRank, r.shape slotCount 1 = true := by
  intro r hr
  obtain ⟨term,ht,rfl⟩ := List.mem_map.mp hr
  exact asRank_shape term (List.all_eq_true.mp valid term ht)

private theorem asRank_entry (t : Monomial × Int) (i : Nat) :
    (asRank t).entry i 0 = if i = slot t.1 then t.2 else 0 := by
  simp only [asRank, RankTerm.entry, List.getElem?_cons_zero, Option.getD_some, one_mul,
    oneHot_entry]
  split <;> simp

private theorem asRank_bound (t : Monomial × Int) :
    (asRank t).bound ≤ |t.2| := by
  simp only [asRank,RankTerm.bound,maxAbs,abs_one,max_eq_left zero_le_one, mul_one]
  conv_rhs => rw [← mul_one |t.2|]
  exact mul_le_mul_of_nonneg_left (oneHot_bound _) (abs_nonneg _)

private theorem asRank_sum_bound (p : SparsePolynomial) :
    ((p.map asRank).map RankTerm.bound).sum ≤ coefficientNorm p := by
  induction p with
  | nil => exact le_rfl
  | cons t rest ih => exact add_le_add (asRank_bound t) ih

private theorem asRank_packed (bits : Nat) (t : Monomial × Int) :
    (asRank t).packed (2^bits) = Int.shiftLeft t.2 (bits * slot t.1) := by
  unfold asRank RankTerm.packed oneHot
  rw [encode_append]
  simp only [List.length_replicate, encode_replicate_zero, encode, mul_zero,
    zero_add, mul_one, add_zero]
  change t.2 * ((2 : Int)^bits)^slot t.1 = t.2 <<< (bits * slot t.1)
  rw [Int.shiftLeft_eq, pow_mul]

private def dense (p : SparsePolynomial) : List Int :=
  sumCoefficients slotCount (p.map asRank)

private theorem encode_dense (bits : Nat) (p : SparsePolynomial) (valid : legal p = true) :
    encode (2^bits) (dense p) = encodeTerms bits p := by
  have shape := rankShapes p valid
  have hlen : ∀ row ∈ p.map asRank, row.coefficients.length = slotCount := by
    intro r hr
    simpa using r.coefficients_length _ _ (shape r hr)
  rw [dense, encode_sumCoefficients _ _ _ hlen]
  simp only [List.map_map, encodeTerms]
  congr 1
  apply List.map_congr_left
  intro term _
  exact asRank_packed bits term

private theorem dense_entry (p : SparsePolynomial) (valid : legal p = true)
    (i : Fin slotCount) :
    (dense p)[i.val]?.getD 0 = ((p.map asRank).map fun row => row.entry i.val 0).sum := by
  have h := sumCoefficients_entry slotCount 1 i.val 0 (p.map asRank)
    (rankShapes p valid) i.isLt (by decide)
  simpa only [dense,Nat.mul_one,Nat.mul_zero,zero_add,Option.getD_some] using
    congrArg (fun x : Option Int => x.getD 0) h

private theorem dense_cons_entry (t : Monomial × Int) (rest : SparsePolynomial)
    (valid : legal (t::rest) = true) (i : Fin slotCount) :
    (dense (t::rest))[i.val]?.getD 0 =
      (if i.val = slot t.1 then t.2 else 0) + (dense rest)[i.val]?.getD 0 := by
  have ht := (Bool.and_eq_true_iff.mp valid).2
  rw [dense_entry _ valid,dense_entry _ ht]
  simp only [List.map_cons,List.sum_cons,asRank_entry]

private theorem one_term_value (weight : ℕ → ℝ) (t : Monomial × Int)
    (valid : legalMonomial t.1 = true) :
    (∑ i : Fin slotCount, ((if i.val = slot t.1 then t.2 else 0 : Int) : ℝ) *
      monomialValue weight (slotMonomial i.val)) = (t.2 : ℝ) * monomialValue weight t.1 := by
  let k : Fin slotCount := ⟨slot t.1, legal_slot valid⟩
  rw [Finset.sum_eq_single k]
  · simp [k,legal_decode valid]
  · intro i _ hi
    have h : i.val ≠ slot t.1 := fun he => hi (Fin.ext he)
    simp [h]
  · simp

private theorem dense_value (weight : ℕ → ℝ) (p : SparsePolynomial) (valid : legal p = true) :
    dot slotCount (dense p) (fun i => monomialValue weight (slotMonomial i.val)) =
      polynomialValue weight p := by
  induction p with
  | nil =>
    simp [dot,dense,sumCoefficients]
  | cons t rest ih =>
    have head := (Bool.and_eq_true_iff.mp valid).1
    have tail := (Bool.and_eq_true_iff.mp valid).2
    have h : dot slotCount (dense (t::rest)) (fun i => monomialValue weight (slotMonomial i.val)) =
        (∑ i : Fin slotCount, ((if i.val = slot t.1 then t.2 else 0 : Int) : ℝ) *
          monomialValue weight (slotMonomial i.val)) +
        dot slotCount (dense rest) (fun i => monomialValue weight (slotMonomial i.val)) := by
      simp only [dot,dense_cons_entry t rest valid,Int.cast_add,add_mul,Finset.sum_add_distrib]
    rw [h, one_term_value weight t head, ih tail]
    cases t
    rfl

/-- The norm bound rules out carries or borrows between lanes, so the
compressed integer comparison gives equality for every weighting. -/
theorem sound (bits : Nat) (left right : SparsePolynomial) (weight : ℕ → ℝ)
    (checked : matchesPacked bits left right = true) :
    polynomialValue weight left = polynomialValue weight right := by
  obtain ⟨context, encoded⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨valid, bound⟩ := Bool.and_eq_true_iff.mp context
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp valid
  have hlen (p) (hp : legal p = true) : (dense p).length = slotCount := by
    unfold dense
    apply sumCoefficients_length
    intro row hrow
    simpa using row.coefficients_length _ _ (rankShapes p hp row hrow)
  have hNorm (p) (v) (hv : v ∈ dense p) : |v| ≤ coefficientNorm p :=
    (abs_le_sum_bounds _ _ _ hv).trans (asRank_sum_bound p)
  have he : dense left = dense right := by
    apply eq_of_encode_eq ((2:Int)^bits) (coefficientNorm left) (coefficientNorm right)
      (by positivity) (of_decide_eq_true bound) _ _
      ((hlen left hl).trans (hlen right hr).symm) (hNorm left) (hNorm right)
    rw [encode_dense _ _ hl,encode_dense _ _ hr]
    exact beq_iff_eq.mp encoded
  rw [← dense_value _ _ hl, ← dense_value _ _ hr, he]

theorem sound_bounded (bits : Nat) (limit : Int) (left right : SparsePolynomial)
    (weight : Nat → Real) (valid : legal right = true)
    (bound : coefficientNorm right ≤ limit)
    (checked : matchesPackedBounded bits limit left right = true) :
    polynomialValue weight left = polynomialValue weight right := by
  obtain ⟨context, encoded⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨hl, lt⟩ := Bool.and_eq_true_iff.mp context
  have hlt : coefficientNorm left + coefficientNorm right < (2:Int)^bits :=
    (add_le_add (le_refl (coefficientNorm left)) bound).trans_lt (of_decide_eq_true lt)
  exact sound bits left right weight
    (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨hl,valid⟩, decide_eq_true hlt⟩,encoded⟩)

/-- Gather the norm and the encoded integer together, rejecting an
illegal term before processing the rest of the polynomial. -/
private def collect (bits : Nat) (norm code : Int) :
    SparsePolynomial → Option (Int × Int)
  | [] => some (norm,code)
  | term::rest =>
    match legalMonomial term.1 with
    | false => none
    | true => collect bits (norm + max term.2 (-term.2)) (code + Int.shiftLeft term.2 (bits * slot term.1)) rest

private theorem legal_cons (term : Monomial × Int) (rest : SparsePolynomial) :
    legal (term :: rest) = (legalMonomial term.1 && legal rest) := rfl

private theorem collect_eq (bits : Nat) (norm code : Int) (p : SparsePolynomial) :
    collect bits norm code p = (match legal p with
      | false => none
      | true => some (norm + coefficientNorm p, code + encodeTerms bits p)) := by
  induction p generalizing norm code with
  | nil => simp [collect, legal, coefficientNorm, encodeTerms]
  | cons term rest ih =>
    cases h : legalMonomial term.1 <;>
      simp [collect, legal_cons, h, coefficientNorm, encodeTerms, ih, add_assoc]

def matchesPackedFused (bits : Nat) (left right : SparsePolynomial) : Bool :=
  match collect bits 0 0 left, collect bits 0 0 right with
  | some (a,c), some (b,d) => decide (a + b < (2:Int)^bits) && (c == d)
  | _, _ => false

theorem matchesPackedFused_eq (bits : Nat) (left right : SparsePolynomial) :
    matchesPackedFused bits left right = matchesPacked bits left right := by
  simp only [matchesPackedFused, collect_eq, zero_add, matchesPacked]
  cases hl : legal left <;> cases hr : legal right <;> simp_all

theorem sound_fused (bits : Nat) (left right : SparsePolynomial) (weight : ℕ → ℝ)
    (checked : matchesPackedFused bits left right = true) :
    polynomialValue weight left = polynomialValue weight right :=
  sound bits left right weight ((matchesPackedFused_eq bits left right) ▸ checked)

#print axioms sound
#print axioms sound_fused

end Jacobson.Certificate.PackedPolynomial





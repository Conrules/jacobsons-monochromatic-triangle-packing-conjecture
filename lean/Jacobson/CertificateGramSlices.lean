import Jacobson.CertificateGramColumn

namespace Jacobson.Certificate.PackedGram

def WideRankVector.slicePacked (base dimension offset count : Nat) (r : WideRankVector) : Int :=
  let right := List.ofFn (fun j : Fin count => r.coefficient base (offset + j.val))
  (r.multiplier : Int) * (r.leftPacked base dimension * encode ((base : Int) ^ dimension) right)

private theorem slice_right (base dimension offset count : Nat) (r : WideRankVector)
    (valid : offset + count ≤ dimension) :
    ((r.decode base dimension).slice offset count).right =
      List.ofFn (fun j : Fin count => r.coefficient base (offset + j.val)) := by
  have length : ((r.decode base dimension).slice offset count).right.length = count := by
    simp only [RankVector.slice, List.length_take, List.length_drop, r.length_decode]
    exact min_eq_left (by omega)
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using length
  · intro j hj h'
    simp only [List.length_ofFn] at h'
    have hcoeff := r.coefficient_eq base dimension (offset+j) (by omega)
    have hidx : offset+j < (r.decode base dimension).vector.length := by
      rw [r.length_decode]
      omega
    rw [List.getElem?_eq_getElem hidx, Option.getD_some] at hcoeff
    change j < (((r.decode base dimension).vector.drop offset).take count).length at hj
    change (((r.decode base dimension).vector.drop offset).take count)[j] = _
    rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    exact hcoeff

theorem WideRankVector.slicePacked_eq (base dimension offset count : Nat) (r : WideRankVector)
    (valid : offset + count ≤ dimension) :
    ((r.decode base dimension).slice offset count).packed (base : Int) =
      r.slicePacked base dimension offset count := by
  unfold RankTerm.packed WideRankVector.slicePacked
  have hleft : ((r.decode base dimension).slice offset count).left = (r.decode base dimension).vector := rfl
  rw [slice_right base dimension offset count r valid, hleft, r.encode_eq, r.length_decode]
  rfl

private theorem maxAbs_bounds (xs : List Int) (magnitude : Nat)
    (bounded : ∀ x ∈ xs, |x| ≤ (magnitude : Int)) : maxAbs xs ≤ (magnitude : Int) := by
  induction xs with
  | nil => exact Int.natCast_nonneg _
  | cons hd tail ih =>
    exact max_le (bounded hd List.mem_cons_self)
      (ih fun x hx => bounded x (List.mem_cons_of_mem _ hx))

private theorem source_bound (base dimension offset count magnitude : Nat) (r : WideRankVector)
    (accepted : r.checkBounds base dimension magnitude = true) :
    ((r.decode base dimension).slice offset count).bound ≤
      (r.multiplier : Int) * magnitude * magnitude := by
  have h (x : Int) (hx : x ∈ (r.decode base dimension).vector) : |x| ≤ (magnitude : Int) :=
    of_decide_eq_true (List.all_eq_true.mp accepted x hx)
  have hleft := maxAbs_bounds _ _ h
  have hright : maxAbs ((r.decode base dimension).slice offset count).right ≤ (magnitude : Int) := by
    apply maxAbs_bounds
    intro x hx
    exact h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  change |(r.multiplier : Int)| * maxAbs ((r.decode base dimension).slice offset count).right *
    maxAbs (r.decode base dimension).vector ≤ _
  rw [abs_of_nonneg (Int.natCast_nonneg r.multiplier)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hright (Int.natCast_nonneg r.multiplier))
    hleft (maxAbs_nonneg _) (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))

def WideRankVector.sliceSum (base dimension offset count : Nat) (rows : List WideRankVector) : Int :=
  (rows.map fun r => r.slicePacked base dimension offset count).sum

theorem WideRankVector.slice_sound_encoded (base dimension magnitude cap offset count : Nat)
    (rows : List WideRankVector) (claimed : WideRankVector) (valid : offset + count ≤ dimension)
    (hb : 0 < base)
    (accepted : rows.all (WideRankVector.checkBounds base dimension magnitude) = true)
    (acceptedSlice : claimed.checkBounds base (dimension*count) cap = true)
    (enough : rowsBound magnitude rows + (cap : Int) < (base : Int))
    (same : sliceSum base dimension offset count rows = claimed.leftPacked base (dimension*count)) :
    sumCoefficients (dimension*count) (rows.map fun row => (row.decode base dimension).slice offset count) =
      (claimed.decode base (dimension*count)).vector := by
  let terms := rows.map fun row => (row.decode base dimension).slice offset count
  have hlen (r : RankTerm) (hr : r ∈ terms) : r.coefficients.length = dimension * count := by
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp hr
    apply RankTerm.coefficients_length
    have hl : ((row.decode base dimension).slice offset count).left.length = dimension :=
      row.length_decode base dimension
    simp only [RankTerm.shape, hl, slice_right base dimension offset count row valid,
      List.length_ofFn, beq_self_eq_true, Bool.and_self]
  have hbnd : ∀ rs : List WideRankVector,
      rs.all (WideRankVector.checkBounds base dimension magnitude) = true →
      (rs.map fun r => ((r.decode base dimension).slice offset count).bound).sum ≤ rowsBound magnitude rs := by
    intro rs ha
    induction rs with
    | nil => exact le_rfl
    | cons r rs ih =>
      obtain ⟨hr, ht⟩ := Bool.and_eq_true_iff.mp ha
      exact add_le_add (source_bound base dimension offset count magnitude r hr) (ih ht)
  change sumCoefficients (dimension*count) terms = _
  apply eq_of_encode_eq (base : Int) (rowsBound magnitude rows) (cap : Int)
    (by exact_mod_cast hb) enough
  · rw [sumCoefficients_length _ _ hlen, claimed.length_decode]
  · intro x hx
    exact (abs_le_sum_bounds _ _ _ hx).trans (by simpa only [terms, List.map_map,
      Function.comp_def] using (hbnd rows accepted))
  · intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp acceptedSlice x hx)
  · rw [encode_sumCoefficients _ _ _ hlen, claimed.encode_eq, ← same, sliceSum]
    unfold terms
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun row _ => row.slicePacked_eq base dimension offset count valid

end Jacobson.Certificate.PackedGram

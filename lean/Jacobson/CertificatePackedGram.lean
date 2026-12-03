import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.List.Forall2
import Mathlib.Data.Int.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Jacobson.Certificate.PackedGram

/-- Signed integer digits in little-endian order. The base is chosen large
enough to recover differences of all coefficients, including negative ones. -/
def encode (base : Int) : List Int → Int
  | [] => 0
  | hd :: tail => hd + base * encode base tail

theorem encode_append (base : Int) (left right : List Int) :
    encode base (left ++ right) = encode base left + base ^ left.length * encode base right := by
  induction left with
  | nil => simp [encode]
  | cons hd tail ih =>
    simp only [List.cons_append, List.length_cons, encode, ih, pow_succ]
    ring

theorem encode_scale (base multiplier : Int) (left : List Int) :
    encode base (left.map (multiplier * ·)) = multiplier * encode base left := by
  induction left with
  | nil => simp [encode]
  | cons hd tail ih =>
    simp only [List.map_cons, encode, ih]
    ring

theorem encode_replicate_zero (base : Int) (n : Nat) :
    encode base (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, encode, ih]

theorem encode_zipWith_add (base : Int) (left right : List Int)
    (sameLength : left.length = right.length) :
    encode base (List.zipWith (· + ·) left right) = encode base left + encode base right := by
  induction left generalizing right with
  | nil =>
    have h : right = [] := List.length_eq_zero_iff.mp sameLength.symm
    subst right
    rfl
  | cons hd tail ih =>
    cases right with
    | nil => simp at sameLength
    | cons rd rt =>
      have h : tail.length = rt.length := by simpa using sameLength
      simp only [List.zipWith_cons_cons, encode, ih _ h]
      ring

def outer (left right : List Int) : List Int :=
  right.flatMap fun v => left.map (v * ·)

theorem outer_length (left right : List Int) :
    (outer left right).length = left.length * right.length := by
  induction right with
  | nil => simp [outer]
  | cons hd tail ih =>
    change (left.map (hd * ·) ++ outer left tail).length = left.length * (hd :: tail).length
    simp only [List.length_append, List.length_map, List.length_cons, ih, Nat.mul_succ]
    omega

theorem encode_outer (base : Int) (left right : List Int) :
    encode base (outer left right) = encode base left * encode (base ^ left.length) right := by
  induction right with
  | nil => simp [outer, encode]
  | cons hd tail ih =>
    change encode base (left.map (hd * ·) ++ outer left tail) = _
    rw [encode_append, encode_scale, List.length_map, ih, encode]
    ring

structure RankTerm where
  multiplier : Int
  left : List Int
  right : List Int

def RankTerm.coefficients (row : RankTerm) : List Int :=
  (outer row.left row.right).map (row.multiplier * ·)

def RankTerm.packed (base : Int) (row : RankTerm) : Int :=
  row.multiplier * (encode base row.left * encode (base ^ row.left.length) row.right)

theorem RankTerm.encode_coefficients (base : Int) (row : RankTerm) :
    encode base row.coefficients = row.packed base := by
  rw [RankTerm.coefficients, RankTerm.packed, encode_scale, encode_outer]

def RankTerm.shape (height width : Nat) (row : RankTerm) : Bool :=
  (row.left.length == height) && (row.right.length == width)

theorem RankTerm.coefficients_length (row : RankTerm) (height width : Nat)
    (shape : row.shape height width = true) :
    row.coefficients.length = height * width := by
  obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp shape
  simp [RankTerm.coefficients, outer_length, beq_iff_eq.mp hl, beq_iff_eq.mp hr]

def sumCoefficients (size : Nat) : List RankTerm → List Int
  | [] => List.replicate size 0
  | hd :: tail => List.zipWith (· + ·) hd.coefficients (sumCoefficients size tail)

theorem sumCoefficients_length (size : Nat) (rows : List RankTerm)
    (h : ∀ row ∈ rows, row.coefficients.length = size) :
    (sumCoefficients size rows).length = size := by
  induction rows with
  | nil => simp [sumCoefficients]
  | cons hd tail ih =>
    have hh := h hd List.mem_cons_self
    have ht := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    simp [sumCoefficients, hh, ht]

theorem encode_sumCoefficients (base : Int) (size : Nat) (rows : List RankTerm)
    (h : ∀ row ∈ rows, row.coefficients.length = size) :
    encode base (sumCoefficients size rows) = (rows.map fun row => row.packed base).sum := by
  induction rows with
  | nil => simp [sumCoefficients, encode_replicate_zero]
  | cons hd tail ih =>
    have hh := h hd List.mem_cons_self
    have ht : ∀ r ∈ tail, r.coefficients.length = size := fun r hr =>
      h r (List.mem_cons_of_mem _ hr)
    simp only [sumCoefficients, List.map_cons, List.sum_cons]
    rw [encode_zipWith_add base _ _ (hh.trans (sumCoefficients_length _ _ ht).symm),
      RankTerm.encode_coefficients, ih ht]

def maxAbs : List Int → Int
  | [] => 0
  | hd :: tail => max |hd| (maxAbs tail)

theorem maxAbs_nonneg (xs : List Int) : 0 ≤ maxAbs xs := by
  cases xs with
  | nil => exact le_rfl
  | cons hd tl => exact (abs_nonneg _).trans (le_max_left _ _)

theorem abs_le_maxAbs {x : Int} {xs : List Int} (occurs : x ∈ xs) : |x| ≤ maxAbs xs := by
  induction xs with
  | nil => simp at occurs
  | cons hd tl ih =>
    cases List.mem_cons.mp occurs with
    | inl heq => subst hd; exact le_max_left _ _
    | inr h => exact (ih h).trans (le_max_right _ _)

def RankTerm.bound (row : RankTerm) : Int :=
  |row.multiplier| * maxAbs row.right * maxAbs row.left

theorem RankTerm.bound_nonneg (row : RankTerm) : 0 ≤ row.bound :=
  mul_nonneg (mul_nonneg (abs_nonneg _) (maxAbs_nonneg _)) (maxAbs_nonneg _)

theorem RankTerm.abs_le_bound (row : RankTerm) (v : Int) (h : v ∈ row.coefficients) :
    |v| ≤ row.bound := by
  obtain ⟨_, hx, rfl⟩ := List.mem_map.mp h
  obtain ⟨b, hb, hy⟩ := List.mem_flatMap.mp hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
  rw [RankTerm.bound, abs_mul, abs_mul, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_le_maxAbs hb) (abs_nonneg _))
    (abs_le_maxAbs ha) (abs_nonneg _)
    (mul_nonneg (abs_nonneg _) (maxAbs_nonneg _))

private theorem abs_le_zip_sum (left right : List Int) (a b : Int)
    (boundLeft : ∀ x ∈ left, |x| ≤ a) (boundRight : ∀ y ∈ right, |y| ≤ b)
    (v : Int) (occurs : v ∈ List.zipWith (· + ·) left right) : |v| ≤ a + b := by
  induction left generalizing right with
  | nil => simp at occurs
  | cons l ls ih =>
    cases right with
    | nil => simp at occurs
    | cons r rs =>
      rw [List.zipWith_cons_cons, List.mem_cons] at occurs
      rcases occurs with rfl | tail
      · exact (abs_add_le l r).trans (add_le_add (boundLeft _ List.mem_cons_self)
          (boundRight _ List.mem_cons_self))
      · exact ih rs (fun x hx => boundLeft x (List.mem_cons_of_mem _ hx))
          (fun y hy => boundRight y (List.mem_cons_of_mem _ hy)) tail

theorem abs_le_sum_bounds (size : Nat) (rows : List RankTerm) (v : Int)
    (h : v ∈ sumCoefficients size rows) :
    |v| ≤ (rows.map RankTerm.bound).sum := by
  induction rows generalizing v with
  | nil =>
    have hv : v = 0 := List.eq_of_mem_replicate h
    simp [hv]
  | cons hd tail ih =>
    exact abs_le_zip_sum hd.coefficients (sumCoefficients size tail) hd.bound
      (tail.map RankTerm.bound).sum hd.abs_le_bound ih v h

theorem eq_of_encode_eq (base boundLeft boundRight : Int)
    (hbase : 0 < base) (hbound : boundLeft + boundRight < base)
    (left right : List Int) (hlen : left.length = right.length)
    (hl : ∀ x ∈ left, |x| ≤ boundLeft) (hr : ∀ y ∈ right, |y| ≤ boundRight)
    (heq : encode base left = encode base right) : left = right := by
  induction left generalizing right with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons x xs ih =>
    cases right with
    | nil => simp at hlen
    | cons y ys =>
      have subtraction : x - y = base * (encode base ys - encode base xs) := by
        simp only [encode] at heq
        linarith [mul_sub base (encode base ys) (encode base xs)]
      have small : |x - y| < base := calc
        |x - y| = |x + -y| := rfl
        _ ≤ |x| + |-y| := abs_add_le _ _
        _ ≤ boundLeft + boundRight := by
          simpa only [abs_neg] using add_le_add (hl x List.mem_cons_self) (hr y List.mem_cons_self)
        _ < base := hbound
      have tailsEqual : encode base ys = encode base xs := by
        by_contra hne
        have h1 : 1 ≤ |encode base ys - encode base xs| := Int.one_le_abs (sub_ne_zero.mpr hne)
        have h2 : base ≤ |x - y| := calc
          base = base * 1 := (mul_one _).symm
          _ ≤ base * |encode base ys - encode base xs| := mul_le_mul_of_nonneg_left h1 hbase.le
          _ = |x - y| := by rw [subtraction, abs_mul, abs_of_pos hbase]
        exact (not_lt_of_ge h2) small
      have headsEqual : x = y := by
        rw [tailsEqual, sub_self, mul_zero] at subtraction
        exact sub_eq_zero.mp subtraction
      exact congrArg₂ List.cons headsEqual (ih ys (by simpa using hlen)
        (fun z hz => hl z (List.mem_cons_of_mem _ hz))
        (fun z hz => hr z (List.mem_cons_of_mem _ hz)) tailsEqual.symm)

def check (base : Int) (height width : Nat) (rows : List RankTerm) (claimed : List Int) : Bool :=
  decide (0 < base) && (claimed.length == height * width) &&
    rows.all (RankTerm.shape height width) &&
    decide ((rows.map RankTerm.bound).sum + maxAbs claimed < base) &&
    (encode base claimed == (rows.map fun row => row.packed base).sum)

/-- The packed scalar equality recovers the complete list of exact
rank-one matrix coefficients; the checked bounds exclude digit carries. -/
theorem sound (base : Int) (height width : Nat) (rows : List RankTerm) (claimed : List Int)
    (checked : check base height width rows claimed = true) :
    sumCoefficients (height * width) rows = claimed := by
  obtain ⟨hc, hpacked⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨hb, hbound⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨ha, hrows⟩ := Bool.and_eq_true_iff.mp hb
  obtain ⟨hbase, hlen⟩ := Bool.and_eq_true_iff.mp ha
  have hshape (row : RankTerm) (h : row ∈ rows) :
      row.coefficients.length = height * width :=
    row.coefficients_length _ _ (List.all_eq_true.mp hrows row h)
  apply eq_of_encode_eq base ((rows.map RankTerm.bound).sum) (maxAbs claimed)
    (of_decide_eq_true hbase) (of_decide_eq_true hbound)
  · rw [sumCoefficients_length _ _ hshape, beq_iff_eq.mp hlen]
  · exact fun v hv => abs_le_sum_bounds _ _ v hv
  · exact fun _ hv => abs_le_maxAbs hv
  · rw [encode_sumCoefficients _ _ _ hshape, beq_iff_eq.mp hpacked]

structure RankVector where
  multiplier : Nat
  vector : List Int

def RankVector.slice (offset width : Nat) (row : RankVector) : RankTerm :=
  ⟨row.multiplier, row.vector, (row.vector.drop offset).take width⟩

def checkSlice (base : Int) (height offset width : Nat) (rows : List RankVector)
    (claimed : List Int) : Bool :=
  check base height width (rows.map (RankVector.slice offset width)) claimed

theorem slice_sound (base : Int) (height offset width : Nat) (rows : List RankVector)
    (claimed : List Int) (checked : checkSlice base height offset width rows claimed = true) :
    sumCoefficients (height * width) (rows.map (RankVector.slice offset width)) = claimed :=
  sound base height width _ claimed checked

/-- Balanced accumulation avoids multiplying a growing array of signed
digits by the base once per entry of a large matrix. -/
def encodePow2 (bits : Nat) : Nat → List Int → Int
  | 0, digits => encode (2 ^ bits) digits
  | levels + 1, digits =>
    let split := digits.length / 2
    let left := digits.take split
    let right := digits.drop split
    encodePow2 bits levels left + (2 ^ (bits * left.length)) * encodePow2 bits levels right

theorem encodePow2_eq (bits levels : Nat) (digits : List Int) :
    encodePow2 bits levels digits = encode (2 ^ bits) digits := by
  induction levels generalizing digits with
  | zero => rfl
  | succ levels ih =>
    let split := digits.length / 2
    change encodePow2 bits levels (digits.take split) +
      (2 ^ (bits * (digits.take split).length)) * encodePow2 bits levels (digits.drop split) = _
    rw [ih, ih, pow_mul, ← encode_append, List.take_append_drop]

def RankTerm.packedPow2 (bits : Nat) (row : RankTerm) : Int :=
  row.multiplier * (encodePow2 bits 5 row.left *
    encodePow2 (bits * row.left.length) 5 row.right)

theorem RankTerm.packedPow2_eq (bits : Nat) (row : RankTerm) :
    row.packedPow2 bits = row.packed (2 ^ bits) := by
  simp only [RankTerm.packedPow2, RankTerm.packed, encodePow2_eq, pow_mul]

def checkPow2 (bits : Nat) (height width : Nat) (rows : List RankTerm) (claimed : List Int) : Bool :=
  let base : Int := 2 ^ bits
  decide (0 < base) && (claimed.length == height * width) &&
    rows.all (RankTerm.shape height width) &&
    decide ((rows.map RankTerm.bound).sum + maxAbs claimed < base) &&
    (encodePow2 bits 8 claimed == (rows.map fun row => row.packedPow2 bits).sum)

theorem checkPow2_eq (bits : Nat) (height width : Nat) (rows : List RankTerm) (claimed : List Int) :
    checkPow2 bits height width rows claimed = check (2 ^ bits) height width rows claimed := by
  simp only [checkPow2, check, encodePow2_eq, RankTerm.packedPow2_eq]

def checkSlicePow2 (bits : Nat) (height offset width : Nat) (rows : List RankVector)
    (claimed : List Int) : Bool :=
  checkPow2 bits height width (rows.map (RankVector.slice offset width)) claimed

theorem slice_pow2_sound (bits : Nat) (height offset width : Nat) (rows : List RankVector)
    (claimed : List Int) (checked : checkSlicePow2 bits height offset width rows claimed = true) :
    sumCoefficients (height * width) (rows.map (RankVector.slice offset width)) = claimed := by
  apply slice_sound (2 ^ bits) height offset width
  simpa only [checkSlicePow2, checkPow2_eq, checkSlice] using checked

end Jacobson.Certificate.PackedGram

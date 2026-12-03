import Jacobson.CertificatePackedGram

namespace Jacobson.Certificate.PackedGram

structure CoefficientCaps where
  multiplier : Nat
  digit : Nat
  claimed : Nat

private theorem maxAbs_le {xs : List Int} {bound : Int} (nonnegative : 0 ≤ bound)
    (valid : ∀ x ∈ xs, |x| ≤ bound) : maxAbs xs ≤ bound := by
  induction xs with
  | nil => exact nonnegative
  | cons head tail ih =>
    exact max_le (valid head List.mem_cons_self)
      (ih fun x hx => valid x (List.mem_cons_of_mem _ hx))

def CoefficientCaps.rankBound (caps : CoefficientCaps) : Int :=
  (caps.multiplier : Int) * caps.digit * caps.digit

def CoefficientCaps.totalBound (caps : CoefficientCaps) (rows : List RankTerm) : Int :=
  (rows.length : Int) * caps.rankBound

def CoefficientCaps.termsOK (caps : CoefficientCaps) (row : RankTerm) : Bool :=
  decide (|row.multiplier| ≤ (caps.multiplier : Int)) &&
    row.left.all (fun digit => decide (|digit| ≤ (caps.digit : Int))) &&
    row.right.all (fun digit => decide (|digit| ≤ (caps.digit : Int)))

private theorem rankBound_of_termsOK (caps : CoefficientCaps) (row : RankTerm)
    (accepted : caps.termsOK row = true) : row.bound ≤ caps.rankBound := by
  obtain ⟨h₁, hright⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨hmult, hleft⟩ := Bool.and_eq_true_iff.mp h₁
  have hl : maxAbs row.left ≤ (caps.digit : Int) :=
    maxAbs_le (Int.natCast_nonneg _)
      (fun d hd => of_decide_eq_true (List.all_eq_true.mp hleft d hd))
  have hr : maxAbs row.right ≤ (caps.digit : Int) :=
    maxAbs_le (Int.natCast_nonneg _)
      (fun d hd => of_decide_eq_true (List.all_eq_true.mp hright d hd))
  unfold RankTerm.bound CoefficientCaps.rankBound
  exact mul_le_mul (mul_le_mul (of_decide_eq_true hmult) hr (maxAbs_nonneg _)
    (Int.natCast_nonneg _)) hl (maxAbs_nonneg _)
    (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))

private theorem totalBound_of_termsOK (caps : CoefficientCaps) (rows : List RankTerm)
    (accepted : rows.all caps.termsOK = true) :
    (rows.map RankTerm.bound).sum ≤ caps.totalBound rows := by
  induction rows with
  | nil => simp [CoefficientCaps.totalBound]
  | cons hd tl ih =>
    obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp accepted
    have h := add_le_add (rankBound_of_termsOK caps hd hhead) (ih htail)
    simpa [CoefficientCaps.totalBound, Nat.succ_eq_add_one, add_mul, add_comm] using h

/-- This check uses explicit absolute bounds. Each digit is visited once in
the range check and the packed products use balanced accumulation. -/
def checkPow2Fast (bits : Nat) (caps : CoefficientCaps) (height width : Nat)
    (rows : List RankTerm) (claimed : List Int) : Bool :=
  let base : Int := 2 ^ bits
  decide (0 < base) &&
    (claimed.length == height * width) &&
    rows.all (RankTerm.shape height width) &&
    rows.all caps.termsOK &&
    claimed.all (fun digit => decide (|digit| ≤ (caps.claimed : Int))) &&
    decide (caps.totalBound rows + (caps.claimed : Int) < base) &&
    (encodePow2 bits 8 claimed == (rows.map fun row => row.packedPow2 bits).sum)

theorem checkPow2Fast_sound (bits : Nat) (caps : CoefficientCaps) (height width : Nat)
    (rows : List RankTerm) (claimed : List Int) (accepted : checkPow2Fast bits caps
      height width rows claimed = true) :
    sumCoefficients (height * width) rows = claimed := by
  obtain ⟨h₁, hpacked⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨h₂, hbound⟩ := Bool.and_eq_true_iff.mp h₁
  obtain ⟨h₃, hcb⟩ := Bool.and_eq_true_iff.mp h₂
  obtain ⟨h₄, hrb⟩ := Bool.and_eq_true_iff.mp h₃
  obtain ⟨h₅, hshape⟩ := Bool.and_eq_true_iff.mp h₄
  obtain ⟨hbase, hlen⟩ := Bool.and_eq_true_iff.mp h₅
  have valid (row : RankTerm) (occurs : row ∈ rows) :
      row.coefficients.length = height * width :=
    row.coefficients_length _ _ (List.all_eq_true.mp hshape row occurs)
  apply eq_of_encode_eq (2 ^ bits) (caps.totalBound rows) caps.claimed
    (of_decide_eq_true hbase) (of_decide_eq_true hbound)
  · rw [sumCoefficients_length _ _ valid, beq_iff_eq.mp hlen]
  · intro digit occurs
    exact (abs_le_sum_bounds _ _ _ occurs).trans (totalBound_of_termsOK caps rows hrb)
  · exact fun digit hd => of_decide_eq_true (List.all_eq_true.mp hcb digit hd)
  · have h := beq_iff_eq.mp hpacked
    simp only [encodePow2_eq, RankTerm.packedPow2_eq] at h
    rw [encode_sumCoefficients _ _ _ valid, ← h]

def checkFastSlice (bits : Nat) (caps : CoefficientCaps) (height offset width : Nat)
    (rows : List RankVector) (claimed : List Int) : Bool :=
  checkPow2Fast bits caps height width (rows.map (RankVector.slice offset width)) claimed

theorem fast_slice_sound (bits : Nat) (caps : CoefficientCaps) (height offset width : Nat)
    (rows : List RankVector) (claimed : List Int)
    (accepted : checkFastSlice bits caps height offset width rows claimed = true) :
    sumCoefficients (height * width) (rows.map (RankVector.slice offset width)) = claimed :=
  checkPow2Fast_sound bits caps height width _ claimed accepted

private theorem slice_shape (row : RankVector) (height offset width : Nat)
    (hlen : row.vector.length = height) (bound : offset + width ≤ height) :
    (row.slice offset width).shape height width = true := by
  have htake : width ≤ row.vector.length - offset := by omega
  have takeLength : ((row.vector.drop offset).take width).length = width :=
    List.length_take_of_le (by simpa only [List.length_drop] using htake)
  simp only [RankTerm.shape, RankVector.slice, hlen, takeLength, beq_self_eq_true, Bool.and_self]

/-- Two adjacent checked slices concatenate to the exact wider slice. -/
theorem rankSlices_append (rows : List RankVector) (height offset first second : Nat)
    (shape : ∀ row ∈ rows, row.vector.length = height) (bound : offset + first + second ≤ height) :
    sumCoefficients (height * (first + second)) (rows.map (RankVector.slice offset (first + second))) =
      sumCoefficients (height * first) (rows.map (RankVector.slice offset first)) ++
        sumCoefficients (height * second) (rows.map (RankVector.slice (offset + first) second)) := by
  induction rows with
  | nil => simp only [List.map_nil, sumCoefficients, Nat.mul_add, List.replicate_add]
  | cons hd tl ih =>
    have hh := shape hd List.mem_cons_self
    have ht := fun row h => shape row (List.mem_cons_of_mem _ h)
    have hs (row : RankTerm) (h : row ∈ tl.map (RankVector.slice offset first)) :
        row.coefficients.length = height * first := by
      obtain ⟨original, hmem, rfl⟩ := List.mem_map.mp h
      exact RankTerm.coefficients_length _ _ _
        (slice_shape original height offset first (ht original hmem) (by omega))
    have append :
        (hd.slice offset (first + second)).coefficients =
          (hd.slice offset first).coefficients ++ (hd.slice (offset + first) second).coefficients := by
      simp only [RankTerm.coefficients, RankVector.slice, List.take_add, List.drop_drop, outer,
        List.flatMap_append, List.map_append]
    simp only [List.map_cons, sumCoefficients, ih ht, append]
    apply List.zipWith_append
    exact
      (RankTerm.coefficients_length _ _ _ (slice_shape hd height offset first hh (by omega))).trans
        (sumCoefficients_length _ _ hs).symm

end Jacobson.Certificate.PackedGram

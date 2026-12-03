import Jacobson.CertificateGramColumn
import Mathlib.Data.Nat.Bitwise

namespace Jacobson.Certificate.PackedGram

/-- A sparse packed mask with the lowest `cap` bits present in every
`width`-bit digit. A bitwise test validates every digit simultaneously. -/
def laneMask (width cap : Nat) : Nat → Nat
  | 0 => 0
  | size+1 => (2^cap - 1) ||| (laneMask width cap size <<< width)

theorem laneMask_bit (width cap size index digit : Nat) (hc : cap ≤ width)
    (hd : digit < width) :
    (laneMask width cap size).testBit (width*index + digit) =
      (decide (index < size) && decide (digit < cap)) := by
  induction size generalizing index with
  | zero => simp [laneMask]
  | succ size ih =>
    cases index with
    | zero =>
      simp only [laneMask, Nat.mul_zero, Nat.zero_add, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
        Nat.testBit_shiftLeft]
      simp [Nat.not_le_of_gt hd]
    | succ index =>
      have hi : width ≤ width * (index+1) + digit := by rw [Nat.mul_succ]; omega
      have hn : ¬ width * (index+1) + digit < cap := by omega
      have he : width * (index+1) + digit - width = width*index+digit := by
        rw [Nat.mul_succ]
        omega
      simp only [laneMask, Nat.testBit_or, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft,
        hi, hn, decide_true, decide_false, Bool.true_and, Bool.false_or, he, ih,
        Nat.succ_lt_succ_iff]

def WideRankVector.packedCheck (mask : Nat) (row : WideRankVector) : Bool :=
  (row.positive &&& mask == row.positive) && (row.negative &&& mask == row.negative)

private theorem digitBound (width cap size index : Nat) (hc : cap ≤ width) (hi : index < size)
    {x : Nat} (h : x &&& laneMask width cap size = x) :
    (x / (2^width)^index) % (2^width) < 2^cap := by
  apply Nat.lt_pow_two_of_testBit
  intro digit hcap
  by_cases hd : digit < width
  · have hbit := congrArg (fun packed : Nat => packed.testBit (width*index+digit)) h
    simp only [Nat.testBit_and, laneMask_bit width cap size index digit hc hd,
      hi, Nat.not_lt_of_ge hcap, decide_true, decide_false, Bool.true_and, Bool.and_false] at hbit
    rw [Nat.testBit_mod_two_pow, ← Nat.pow_mul, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_shiftRight, ← hbit]
    simp
  · simp [Nat.testBit_mod_two_pow, hd]

theorem WideRankVector.checkBounds_of_packed (width cap size mask : Nat)
    (hc : cap ≤ width) (hm : mask = laneMask width cap size) (row : WideRankVector)
    (accepted : row.packedCheck mask = true) : row.checkBounds (2^width) size (2^cap) = true := by
  subst mask
  obtain ⟨pos, neg⟩ := Bool.and_eq_true_iff.mp accepted
  apply List.all_eq_true.mpr
  intro value found
  obtain ⟨i, hi, hv⟩ := List.getElem_of_mem found
  have hi' : i < size := by simpa using hi
  have hp := digitBound width cap size i hc hi' (beq_iff_eq.mp pos)
  have hn := digitBound width cap size i hc hi' (beq_iff_eq.mp neg)
  have he := row.coefficient_eq (2^width) size i hi'
  rw [List.getElem?_eq_getElem hi, Option.getD_some, hv] at he
  apply decide_eq_true
  rw [he, WideRankVector.coefficient, abs_le]
  constructor <;> omega

theorem WideRankVector.list_checkBounds_of_packed (width cap size mask : Nat)
    (hc : cap ≤ width) (hm : mask = laneMask width cap size) (rows : List WideRankVector)
    (accepted : rows.all (WideRankVector.packedCheck mask) = true) :
    rows.all (WideRankVector.checkBounds (2^width) size (2^cap)) = true := by
  apply List.all_eq_true.mpr
  intro row belongs
  exact row.checkBounds_of_packed width cap size mask hc hm
    (List.all_eq_true.mp accepted row belongs)

end Jacobson.Certificate.PackedGram

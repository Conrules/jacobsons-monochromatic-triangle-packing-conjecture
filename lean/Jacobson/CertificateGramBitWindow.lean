import Jacobson.CertificateGramBitSlices

namespace Jacobson.Certificate.PackedGram

/-- Keep a consecutive group of digits of both unsigned channels. -/
def WideRankVector.bitWindow (width start count : Nat) (data : WideRankVector) :
    WideRankVector :=
  let read (x : Nat) := (x >>> (width * start)) &&& (2 ^ (width * count) - 1)
  ⟨0, read data.positive, read data.negative⟩

private theorem bitWindow_digit (x width start count i : Nat) (hi : i < count) :
    (((x >>> (width * start)) &&& (2 ^ (width * count) - 1)) >>> (width * i)) &&&
        (2 ^ width - 1) =
      (x >>> (width * (start + i))) &&& (2 ^ width - 1) := by
  apply Nat.eq_of_testBit_eq
  intro bit
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hbit : bit < width
  · have hbound : width * i + bit < width * count := by
      have hfirst : width * i + bit < width * (i+1) := by rw [Nat.mul_succ]; omega
      exact hfirst.trans_le (Nat.mul_le_mul_left width (by omega))
    simp [hbit, hbound, Nat.mul_add, Nat.add_assoc]
  · simp [hbit]

theorem WideRankVector.bitCoefficient_window (width start count : Nat) (data : WideRankVector)
    (i : Nat) (hi : i < count) :
    (data.bitWindow width start count).bitCoefficient width i =
      data.bitCoefficient width (start + i) := by
  simp only [WideRankVector.bitWindow, WideRankVector.bitCoefficient,
    bitWindow_digit _ width start count i hi]

end Jacobson.Certificate.PackedGram

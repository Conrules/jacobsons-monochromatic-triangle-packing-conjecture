import Jacobson.CertificateGramSlices

namespace Jacobson.Certificate.PackedGram

def WideRankVector.bitCoefficient (width : Nat) (data : WideRankVector) (index : Nat) : Int :=
  let read (bits : Nat) := (bits >>> (width * index)) &&& (2 ^ width - 1)
  (read data.positive : Int) - read data.negative

theorem WideRankVector.bitCoefficient_eq (width : Nat) (data : WideRankVector) (index : Nat) :
    data.bitCoefficient width index = data.coefficient (2 ^ width) index := by
  simp only [WideRankVector.bitCoefficient, WideRankVector.coefficient,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

def WideRankVector.bitLeftPacked (width size : Nat) (data : WideRankVector) : Int :=
  let mask := 2 ^ (width * size) - 1
  ((data.positive &&& mask : Nat) : Int) - (data.negative &&& mask : Nat)

theorem WideRankVector.bitLeftPacked_eq (width size : Nat) (data : WideRankVector) :
    data.bitLeftPacked width size = data.leftPacked (2 ^ width) size := by
  simp only [WideRankVector.bitLeftPacked, WideRankVector.leftPacked,
    Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.pow_mul]

def WideRankVector.spread (width height : Nat) (data : WideRankVector) (start : Nat) : Nat → Int
  | 0 => 0
  | count + 1 =>
    data.bitCoefficient width start +
      (data.spread width height (start + 1) count <<< (width * height))

theorem WideRankVector.spread_eq (width height count : Nat) (data : WideRankVector) (start : Nat) :
    data.spread width height start count =
      encode (((2 ^ width : Nat) : Int) ^ height)
        (List.ofFn fun j : Fin count => data.coefficient (2 ^ width) (start + j.val)) := by
  induction count generalizing start with
  | zero => simp [WideRankVector.spread, encode]
  | succ count ih =>
    simp only [WideRankVector.spread, WideRankVector.bitCoefficient_eq, List.ofFn_succ,
      Fin.val_zero, Nat.add_zero, encode, Int.shiftLeft_eq, ih, Nat.cast_pow, Nat.cast_ofNat,
      pow_mul, Fin.val_succ]
    have hindex (j : Fin count) : start + (j.val + 1) = start + 1 + j.val := by omega
    simp only [hindex, Int.mul_comm]

def WideRankVector.bitSlicePacked (width height offset count : Nat) (data : WideRankVector) : Int :=
  (data.multiplier : Int) * (data.bitLeftPacked width height * data.spread width height offset count)

theorem WideRankVector.bitSlicePacked_eq (width height offset count : Nat) (data : WideRankVector) :
    data.bitSlicePacked width height offset count = data.slicePacked (2 ^ width) height offset count := by
  simp only [WideRankVector.bitSlicePacked, WideRankVector.bitLeftPacked_eq, WideRankVector.spread_eq,
    WideRankVector.slicePacked]

def WideRankVector.bitSliceSum (width height offset count : Nat) (rows : List WideRankVector) : Int :=
  (rows.map fun data => data.bitSlicePacked width height offset count).sum

theorem WideRankVector.bitSliceSum_eq (width height offset count : Nat) (rows : List WideRankVector) :
    bitSliceSum width height offset count rows = sliceSum (2 ^ width) height offset count rows := by
  simp only [bitSliceSum, sliceSum, bitSlicePacked_eq]

end Jacobson.Certificate.PackedGram

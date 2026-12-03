import Jacobson.CertificateCostPermutation
import Jacobson.CertificateCostRealization
import Jacobson.CertificateMaskFeasible

/-! Exact invariance of the four-point lookup and the complete
fifteen-position fee polynomial under simultaneous relabeling. -/
namespace Jacobson.Certificate.Cost.UniversalLower

open Sampling Relabeling MeasureTheory
open scoped BigOperators

theorem encodeBits_lt (bits : List Bool) : encodeBits bits < 2^bits.length := by
  induction bits with
  | nil => decide
  | cons b tl ih =>
    change Nat.bit b (encodeBits tl) < 2^(tl.length+1)
    calc
      _ < Nat.bit false (2^tl.length) := Nat.bit_lt_bit b false ih
      _ = _ := by rw [Nat.bit_val,pow_succ]; simp [mul_comm]

def remapFour (g : Equiv.Perm FourVertex) (mask : ℕ) : ℕ :=
  encodeBits (List.ofFn fun i : FourEdge => mask.testBit (moveSmall g i).val)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem four_table_equivariant :
    ∀ (m : Fin 64) (g : Equiv.Perm FourVertex),
      table.plain (remapFour g m.val) = table.plain m.val ∧
      ∀ j : FourEdge, table.withMark (remapFour g m.val) j.val =
        table.withMark m.val (moveSmall g j).val := by decide

end Jacobson.Certificate.Cost.UniversalLower

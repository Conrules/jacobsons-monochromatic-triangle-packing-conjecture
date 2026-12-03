import Jacobson.CertificateGramPackedEntryKernel

namespace Jacobson.Certificate.PackedGram.SmallBlock

structure Lanes where
  positive : Nat
  negative : Nat
  deriving DecidableEq, BEq, Inhabited, Repr

structure Tile where
  columns : Nat
  blocks : Array Lanes

def slice (w q x : Nat) : Nat := (x >>> (w*(16*q))) &&& (2^(w*16)-1)

def sourceBlock (w q : Nat) (t : NumericGramTile) : Lanes :=
  ⟨slice w q t.positive, slice w q t.negative⟩

def digit (w n x : Nat) : Nat := (x >>> (w*n)) &&& (2^w-1)

def Lanes.read (b : Lanes) (w n : Nat) : Int :=
  (digit w n b.positive : Int) - digit w n b.negative

def pick (t : Tile) (q : Nat) := t.blocks[q]?.getD default

def check (w h : Nat) (t : NumericGramTile) (b : Tile) : Bool :=
  (t.columns == b.columns) && (List.range (h*t.columns/16+1)).all fun q =>
    decide (pick b q = sourceBlock w q t)

def entry (w h : Nat) : List Tile → Nat → Int
  | [], _ => 0
  | t :: ts, n =>
    if n < h*t.columns then (pick t (n/16)).read w (n%16)
    else entry w h ts (n-h*t.columns)

theorem slice_digit (w n x : Nat) :
    digit w (n%16) (slice w (n/16) x) = digit w n x := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [digit,slice,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight]
  by_cases hi : i < w
  · have small : n%16 < 16 := Nat.mod_lt _ (by decide)
    have inside : w*(n%16)+i < w*16 := calc
      _ < w*(n%16)+w := Nat.add_lt_add_left hi _
      _ = w*(n%16+1) := (Nat.mul_succ ..).symm
      _ ≤ w*16 := Nat.mul_le_mul_left _ (by omega)
    have combine : w*(16*(n/16))+(w*(n%16)+i) = w*n+i := by
      rw [← Nat.add_assoc,← Nat.mul_add,Nat.div_add_mod]
    simp [hi,inside,combine]
  · simp [hi]

theorem read_source (w n : Nat) (t : NumericGramTile) :
    (sourceBlock w (n/16) t).read w (n%16) = t.digit w n := by
  change ((digit w (n%16) (slice w (n/16) t.positive) : Nat) : Int) - digit w (n%16) (slice w (n/16) t.negative) = (digit w n t.positive : Int) - digit w n t.negative
  rw [slice_digit,slice_digit]

inductive ValidTiles (w h : Nat) : List NumericGramTile → List Tile → Prop
  | nil : ValidTiles w h [] []
  | cons {t b ts bs} : check w h t b = true → ValidTiles w h ts bs → ValidTiles w h (t::ts) (b::bs)

theorem entry_eq (w h : Nat) {ts : List NumericGramTile} {bs : List Tile}
    (ok : ValidTiles w h ts bs) (n : Nat) :
    entry w h bs n = packedTileDigit w h ts n := by
  induction ok generalizing n with
  | nil => rfl
  | @cons t b ts bs hc _ ih =>
    obtain ⟨dims,blocks⟩ := Bool.and_eq_true_iff.mp hc
    have same : t.columns = b.columns := beq_iff_eq.mp dims
    by_cases hn : n < h*t.columns
    · have block := of_decide_eq_true (List.all_eq_true.mp blocks (n/16)
        (List.mem_range.mpr (by omega)))
      simp only [entry,packedTileDigit,← same,hn,if_true,block,read_source]
    · simp only [entry,packedTileDigit,← same,hn,if_false,ih]

#print axioms entry_eq

end Jacobson.Certificate.PackedGram.SmallBlock


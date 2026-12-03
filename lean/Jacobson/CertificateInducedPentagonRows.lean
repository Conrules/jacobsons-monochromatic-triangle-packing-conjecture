import Jacobson.CertificateFlagOrientedIntegral
import Jacobson.CertificateUniversalLowerCatalog
import Jacobson.EffectiveSupportRoots

/-! A six-vertex flag certificate for the unrestricted induced pentagon density.
All coefficients and all representative-host inequalities are integers. -/
namespace Jacobson.Certificate.InducedPentagon

open Flags Relabeling Sampling
open scoped BigOperators

def orderedPairs (k : Nat) : List (Fin k × Fin k) :=
  (List.finRange k).flatMap fun i => ((List.finRange k).filter (i < ·)).map fun j => (i,j)

def encodePairs {I : Type} (pairs : List (I × I)) (edge : I → I → Bool) : Nat :=
  encodeBits (pairs.map fun (i,j) => edge i j)

theorem root_split_size (r : RootSize) : r.root + (r.attachment + r.attachment) = 6 := by
  cases r <;> rfl

def splitHost (r : RootSize) :
    (Fin r.root ⊕ (Fin r.attachment ⊕ Fin r.attachment)) ≃ Fin 6 :=
  ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans
    (finCongr (root_split_size r))

def rootPosition (r : RootSize) (i : Fin r.root) : Fin 6 :=
  splitHost r (Sum.inl i)

def sidePosition (r : RootSize) (right : Bool) :
    (Fin r.root ⊕ Fin r.attachment) → (Fin r.root ⊕ (Fin r.attachment ⊕ Fin r.attachment))
  | Sum.inl i => Sum.inl i
  | Sum.inr i => Sum.inr (if right then Sum.inr i else Sum.inl i)

def flankPosition (r : RootSize) (right : Bool) (i : Fin (r.root+r.attachment)) : Fin 6 :=
  splitHost r (sidePosition r right (finSumFinEquiv.symm i))

theorem rootPosition_injective (r : RootSize) : Function.Injective (rootPosition r) :=
  (splitHost r).injective.comp Sum.inl_injective

theorem flankPosition_injective (r : RootSize) (right : Bool) :
    Function.Injective (flankPosition r right) := by
  have side : Function.Injective (sidePosition r right) := by
    cases right <;> rintro (a | a) (b | b) h <;> simpa [sidePosition] using h
  exact (splitHost r).injective.comp (side.comp finSumFinEquiv.symm.injective)

def extensionPairs (r : RootSize) : List (Fin (r.root+r.attachment) × Fin (r.root+r.attachment)) :=
  (orderedPairs _).filter fun (_,j) => r.root ≤ j.val

def rootCode (r : RootSize) (edge : Fin 6 → Fin 6 → Bool) : Nat :=
  encodePairs (orderedPairs r.root) (fun i j => edge (rootPosition r i) (rootPosition r j))

def flankCode (r : RootSize) (edge : Fin 6 → Fin 6 → Bool) (right : Bool) : Nat :=
  encodePairs (extensionPairs r) (fun i j => edge (flankPosition r right i) (flankPosition r right j))

structure PackedIntegers where
  width : Nat
  bias : Nat
  word : Nat

def PackedIntegers.get (v : PackedIntegers) (i : Nat) : Int :=
  let code := (v.word >>> (v.width * i)) &&& ((1 <<< v.width) - 1)
  (code : Int) - (v.bias : Int)

structure Block where
  size : RootSize
  rootMask : Nat
  dimension : Nat
  positive : 0 < dimension
  flagIndices : Array Nat
  gram : PackedIntegers
  ranks : List PackedIntegers

def Block.index (b : Block) (code : Nat) : Fin b.dimension :=
  ⟨b.flagIndices[code]?.getD 0 % b.dimension, Nat.mod_lt _ b.positive⟩

def Block.gramEntry (b : Block) (i j : Fin b.dimension) : Int :=
  b.gram.get (i.val*b.dimension+j.val)

def rankValue (rank : PackedIntegers) (flag : Nat) : Int := rank.get flag

def Block.dot (b : Block) (i j : Fin b.dimension) : Int :=
  (b.ranks.map fun r => rankValue r i.val * rankValue r j.val).sum

def Block.checkGram (b : Block) : Bool :=
  (List.finRange b.dimension).all fun i =>
    (List.finRange b.dimension).all fun j => b.gramEntry i j == b.dot i j

theorem Block.gramEntry_eq (b : Block) (h : b.checkGram = true) (i j : Fin b.dimension) :
    b.gramEntry i j = b.dot i j :=
  beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i))
    j (List.mem_finRange j))

def Block.score (b : Block) (edge : Fin 6 → Fin 6 → Bool) : Int :=
  if rootCode b.size edge = b.rootMask then
    b.gramEntry (b.index (flankCode b.size edge false)) (b.index (flankCode b.size edge true))
  else 0

def cycleBit (edge : Fin 6 → Fin 6 → Bool) : Bool :=
  decide (EffectiveSupport.redRegularFive fun i j => edge i.castSucc j.castSucc)

structure Certificate where
  objectiveWeight : Nat
  objective_positive : 0 < objectiveWeight
  blocks : List Block
  upper : Int

def Certificate.score (C : Certificate) (edge : Fin 6 → Fin 6 → Bool) : Int :=
  (if cycleBit edge then (C.objectiveWeight : Int) else 0) +
    (C.blocks.map fun b => b.score edge).sum

def maskBits (mask : Nat) (p : SixPermutations) (i j : Fin 6) : Bool :=
  (i != j) && mask.testBit (edgeBitIndex (p i) (p j))

def Certificate.rowScore (C : Certificate) (mask : Nat) : Int :=
  (allPermutations.map fun p => C.score (maskBits mask p)).sum

def Certificate.checkRows (C : Certificate) (masks : List Nat) : Bool :=
  masks.all fun m => C.rowScore m ≤ C.upper

theorem Certificate.row_le (C : Certificate) {masks : List Nat}
    (h : C.checkRows masks = true) {m : Nat} (hm : m ∈ masks) :
    C.rowScore m ≤ C.upper :=
  of_decide_eq_true (List.all_eq_true.mp h m hm)

end Jacobson.Certificate.InducedPentagon

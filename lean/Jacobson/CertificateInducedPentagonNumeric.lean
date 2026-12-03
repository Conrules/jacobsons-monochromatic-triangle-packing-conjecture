import Jacobson.CertificateRootedPosePartition060Data

/-! Integer execution of the induced-pentagon host comparison. This
module uses only the Lean kernel and the exact list of edge permutations. -/
namespace Jacobson.Certificate.InducedPentagon.Numeric

open RootNumerics

structure Digits where
  width : Nat
  bias : Nat
  word : Nat
  deriving DecidableEq

def Digits.get (v : Digits) (i : Nat) : Int :=
  let code := (v.word >>> (v.width * i)) &&& ((1 <<< v.width) - 1)
  (code : Int) - (v.bias : Int)

structure Block where
  root : List Nat
  left : List Nat
  right : List Nat
  rootMask : Nat
  dimension : Nat
  indices : Array Nat
  gram : Digits
  deriving DecidableEq

def Block.index (b : Block) (code : Nat) : Nat :=
  b.indices[code]?.getD 0 % b.dimension

def Block.score (b : Block) (mask : Nat) : Int :=
  if extract mask b.root = b.rootMask then
    b.gram.get (b.index (extract mask b.left) * b.dimension + b.index (extract mask b.right))
  else 0

def firstFiveEdges : List Nat := [0,1,2,3,5,6,7,9,10,12]

def cycleWords : Nat :=
  0x800200000000000000000000800000000020000000000000000400000040000000000000000000000000000200000020000000000000000400000000010000000000000000000040010000000000000000000000000000000000000000000000000000000

def isCycle (m : Nat) : Bool := cycleWords.testBit (extract m firstFiveEdges)

structure Certificate where
  objectiveWeight : Nat
  blocks : List Block
  upper : Int
  deriving DecidableEq

def Certificate.score (C : Certificate) (m : Nat) : Int :=
  (if isCycle m then (C.objectiveWeight : Int) else 0) + (C.blocks.map fun b => b.score m).sum

def Certificate.poseBlockScore (C : Certificate) (m : Nat) (poses : List (Array Nat)) : Int :=
  (poses.map fun p => C.score (extract m p.toList)).sum

def Certificate.rowScore (C : Certificate) (m : Nat) : Int :=
  (Poses060.partition.map (C.poseBlockScore m)).sum

def Certificate.checkRows (C : Certificate) (masks : List Nat) : Bool :=
  masks.all fun m => C.rowScore m ≤ C.upper

end Jacobson.Certificate.InducedPentagon.Numeric

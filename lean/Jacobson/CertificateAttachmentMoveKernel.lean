import Jacobson.CertificateRootedStateTable

/-! Permute attachment coordinates and compare the corresponding integer
state polynomials. -/
namespace Jacobson.Certificate.RootNumerics

structure AttachmentBit where
  right : Bool
  index : Nat
  deriving DecidableEq, Repr

def AttachmentBit.positions (b : AttachmentBit) (L : Layout) : List Nat :=
  if b.right then L.right else L.left

def AttachmentBit.edge (b : AttachmentBit) (L : Layout) : Nat :=
  (b.positions L)[b.index]?.getD 0

def AttachmentBit.valid (b : AttachmentBit) (L : Layout) : Bool :=
  b.index < (b.positions L).length

def AttachmentBit.read (b : AttachmentBit) (left right : Nat) : Bool :=
  (if b.right then right else left).testBit b.index

def attachmentWord (bs : List AttachmentBit) (left right : Nat) : Nat :=
  (bs.map fun b => b.read left right).foldr (fun b n => cond b (2*n+1) (2*n)) 0

structure AttachmentMove where
  edges : Array Nat
  left : List AttachmentBit
  right : List AttachmentBit
  deriving DecidableEq, Repr

def AttachmentMove.pull (M : AttachmentMove) (positions : List Nat) : List Nat :=
  positions.map (fun e => M.edges[e]?.getD 0)

def AttachmentMove.shape (M : AttachmentMove) (L : Layout) : Bool :=
  ((((M.pull L.root == L.root) &&
    (M.left.map (·.edge L) == M.pull L.left) &&
    (M.right.map (·.edge L) == M.pull L.right))) &&
    (M.left.all (·.valid L) && M.right.all (·.valid L))) &&
    (L.root ++ L.left ++ L.right).all (· < M.edges.size)

def AttachmentMove.checkRows (M : AttachmentMove) (t : StateTable) (left : List Nat) : Bool :=
  left.all fun l =>
    (List.range (2^t.layout.right.length)).all fun r =>
      normalize (relabel M.edges (t.atCodes (attachmentWord M.left l r)
        (attachmentWord M.right l r))) == t.atCodes l r

theorem AttachmentMove.checkRows_append (M : AttachmentMove) (t : StateTable) (a b : List Nat) :
    M.checkRows t (a ++ b) = (M.checkRows t a && M.checkRows t b) := by
  simp [AttachmentMove.checkRows, List.all_append]

end Jacobson.Certificate.RootNumerics

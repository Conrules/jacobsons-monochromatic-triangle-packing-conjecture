
import Jacobson.CertificateRootedNumerics

/-! A rooted flag only reads three colour words. Tabulate the polynomial
once for each possible pair of attachment words and fixed root colour. -/
namespace Jacobson.Certificate.RootNumerics

structure Layout where
  root : List Nat
  left : List Nat
  right : List Nat
  deriving Repr, DecidableEq

def Family.layout (f : Family) : Layout :=
  ⟨f.scheme.root,f.scheme.left,f.scheme.right⟩

structure Group where
  layout : Layout
  rootMask : Nat
  families : List (Family × Nat)

def Group.atCodes (group : Group) (entry : Entry) (left right : Nat) : Polynomial :=
  group.families.flatMap fun (f,g) => f.orientAt (entry g) group.rootMask left right

structure StateWindow where
  first : Nat
  rows : Array (Array Polynomial)

def StateWindow.covers (window : StateWindow) (left : Nat) : Bool :=
  decide (window.first ≤ left ∧ left < window.first+window.rows.size)

def StateWindow.atOffset (window : StateWindow) (offset right : Nat) : Polynomial :=
  ((window.rows[offset]?.getD #[])[right]?).getD []

structure StateTable where
  layout : Layout
  rootMask : Nat
  windows : List StateWindow

def StateTable.atCodes (table : StateTable) (left right : Nat) : Polynomial :=
  match table.windows.find? (fun w => w.covers left) with
  | none => []
  | some w => w.atOffset (left-w.first) right

def StateTable.atMask (table : StateTable) (mask : Nat) : Polynomial :=
  if extract mask table.layout.root == table.rootMask then
    table.atCodes (extract mask table.layout.left) (extract mask table.layout.right)
  else []

/-- One certificate check covers the specified consecutive left words. -/
def checkStateWindow (g : Group) (w : StateWindow) (entry : Entry) : Bool :=
  (List.range w.rows.size).all fun i => (List.range (2^g.layout.right.length)).all fun j =>
    w.atOffset i j == normalize (g.atCodes entry (w.first+i) j)

def StateTable.checkCoverage (table : StateTable) : Bool :=
  (List.range (2^table.layout.left.length)).all fun l =>
    (table.windows.find? (fun w => w.covers l)).isSome

def tableOriented (tables : List StateTable) (mask : Nat) : Polynomial :=
  tables.flatMap fun t => t.atMask mask

def tableAtPose (tables : List StateTable) (mask : Nat) (e : Array Nat) : Polynomial :=
  relabel e (tableOriented tables (extract mask e.toList))

def tableChunk (tables : List StateTable) (mask : Nat) (edges : List (Array Nat)) : Polynomial :=
  normalize (edges.flatMap fun p => normalize (tableAtPose tables mask p))

end Jacobson.Certificate.RootNumerics

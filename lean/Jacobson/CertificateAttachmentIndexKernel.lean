import Jacobson.CertificateAttachmentMoveKernel

namespace Jacobson.Certificate.RootNumerics

/-- Gather the relabeled terms in the fixed order of a target state cell. -/
def gatherMoveTerms (order : List Nat) (p : Polynomial) : Polynomial :=
  let coefficients := p.toArray
  order.map fun i => coefficients[i]?.getD ([], 0)

def AttachmentMove.checkIndexedCell (M : AttachmentMove) (order : List Nat)
    (t : StateTable) (l r : Nat) : Bool :=
  let pulled := relabel M.edges (t.atCodes (attachmentWord M.left l r) (attachmentWord M.right l r))
  (pulled.length == order.length) && (gatherMoveTerms order pulled == t.atCodes l r)

def AttachmentMove.checkIndexedRows (M : AttachmentMove) (order : List Nat)
    (t : StateTable) (left : List Nat) : Bool :=
  left.all fun l => (List.range (2^t.layout.right.length)).all fun r => M.checkIndexedCell order t l r

theorem AttachmentMove.checkIndexedRows_append (M : AttachmentMove) (order : List Nat)
    (t : StateTable) (a b : List Nat) :
    M.checkIndexedRows order t (a ++ b) = (M.checkIndexedRows order t a && M.checkIndexedRows order t b) := by
  simp [AttachmentMove.checkIndexedRows, List.all_append]

end Jacobson.Certificate.RootNumerics

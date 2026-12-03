import Jacobson.CertificateAttachmentIndexKernel
import Jacobson.CertificateAttachmentCellSemantics

namespace Jacobson.Certificate.RootNumerics

theorem gatherMoveTerms_perm (order : List Nat) (p : Polynomial)
    (perm : order.Perm (List.range order.length)) (len : p.length = order.length) :
    (gatherMoveTerms order p).Perm p := by
  have enumeration : (List.range p.length).map (fun i => p.toArray[i]?.getD ([], 0)) = p := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp [List.getElem?_toArray, List.getElem?_eq_getElem hi']
  rw [← len] at perm
  have permuted := perm.map (fun i => p.toArray[i]?.getD ([], 0))
  rw [enumeration] at permuted
  exact permuted

theorem attachment_move_indexed_value (M : AttachmentMove) (order : List Nat)
    (perm : order.Perm (List.range order.length)) (t : StateTable) (shape : M.shape t.layout = true)
    (checks : M.checkIndexedRows order t (List.range (2^t.layout.left.length)) = true)
    (m : Nat) (w : Nat → ℝ) :
    polynomialValue w (relabel M.edges (t.atMask (extract m M.edges.toList))) =
      polynomialValue w (t.atMask m) := by
  apply attachment_move_value_of_cells M t shape _ m w
  intro l r hl hr weight
  have row := List.all_eq_true.mp checks l (List.mem_range.mpr hl)
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp row r (List.mem_range.mpr hr))
  have hp := gatherMoveTerms_perm order _ perm (beq_iff_eq.mp h.1)
  rw [← beq_iff_eq.mp h.2]
  exact (hp.map _).sum_eq.symm

#print axioms attachment_move_indexed_value

end Jacobson.Certificate.RootNumerics

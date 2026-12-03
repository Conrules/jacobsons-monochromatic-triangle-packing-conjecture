import Jacobson.CertificateAttachmentMoveKernel
import Jacobson.CertificateRootedStateSemantics
import Jacobson.CertificateMaskFeasible

namespace Jacobson.Certificate.RootNumerics

open Flags Sampling

private theorem read_attachment_bit (b : AttachmentBit) (L : Layout) (m : Nat)
    (h : b.valid L = true) :
    b.read (extract m L.left) (extract m L.right) = m.testBit (b.edge L) := by
  rcases b with ⟨right,index⟩
  cases right with
  | false =>
    have inside : index < L.left.length := of_decide_eq_true h
    change (Cost.extractMask m L.left).testBit index =
      m.testBit (L.left[index]?.getD 0)
    simp only [List.getElem?_eq_getElem inside, Option.getD_some]
    exact extractMask_bit _ _ _ _ (List.getElem?_eq_getElem inside)
  | true =>
    have inside : index < L.right.length := of_decide_eq_true h
    change (Cost.extractMask m L.right).testBit index =
      m.testBit (L.right[index]?.getD 0)
    simp only [List.getElem?_eq_getElem inside, Option.getD_some]
    exact extractMask_bit _ _ _ _ (List.getElem?_eq_getElem inside)

private theorem attachmentWord_extract (bs : List AttachmentBit) (layout : Layout) (m : Nat)
    (h : bs.all (·.valid layout) = true) :
    attachmentWord bs (extract m layout.left) (extract m layout.right) =
      extract m (bs.map (·.edge layout)) := by
  change encodeBits _ = Cost.extractMask m _
  rw [extractMask_eq_encodeBits m (bs.map (·.edge layout)),List.map_map]
  apply congrArg encodeBits
  apply List.map_congr_left
  intro b hb
  exact read_attachment_bit b layout m (List.all_eq_true.mp h b hb)

private theorem extract_pull (M : AttachmentMove) (m : Nat) (xs : List Nat)
    (h : ∀ e ∈ xs, e < M.edges.size) :
    extract (extract m M.edges.toList) xs = extract m (M.pull xs) := by
  change Cost.extractMask (Cost.extractMask m M.edges.toList) xs =
    Cost.extractMask m (xs.map fun e => M.edges[e]?.getD 0)
  rw [extractMask_eq_encodeBits (Cost.extractMask m M.edges.toList) xs,
    extractMask_eq_encodeBits m (xs.map fun e => M.edges[e]?.getD 0), List.map_map]
  apply congrArg encodeBits
  apply List.map_congr_left
  intro e he
  have hLt := h e he
  have heq : M.edges.toList[e]? = some (M.edges[e]?.getD 0) := by
    rw [Array.getElem?_toList,Array.getElem?_eq_getElem hLt,Option.getD_some]
  exact extractMask_bit _ _ _ _ heq

/-- The checked integer state grid makes the attachment permutation preserve
the value at every mask and every weighting of the edge positions. -/
theorem attachment_move_value (M : AttachmentMove) (t : StateTable)
    (hShape : M.shape t.layout = true)
    (hRows : M.checkRows t (List.range (2^t.layout.left.length)) = true)
    (m : Nat) (w : Nat → ℝ) :
    polynomialValue w (relabel M.edges (t.atMask (extract m M.edges.toList))) =
      polynomialValue w (t.atMask m) := by
  have shape := hShape
  simp only [AttachmentMove.shape,Bool.and_eq_true_iff,beq_iff_eq] at shape
  obtain ⟨⟨⟨⟨root,left⟩,right⟩,⟨ls,rs⟩⟩,safe⟩ := shape
  have bound (e : Nat) (he : e ∈ t.layout.root ++ t.layout.left ++ t.layout.right) :
      e < M.edges.size := of_decide_eq_true (List.all_eq_true.mp safe e he)
  have hRoot : extract (extract m M.edges.toList) t.layout.root = extract m t.layout.root := by
    rw [extract_pull M m _ (fun e h => bound e (List.mem_append.mpr (.inl
      (List.mem_append.mpr (.inl h))))),root]
  have hLeft : extract (extract m M.edges.toList) t.layout.left =
      attachmentWord M.left (extract m t.layout.left) (extract m t.layout.right) := by
    rw [extract_pull M m _ (fun e h => bound e (List.mem_append.mpr (.inl
      (List.mem_append.mpr (.inr h))))),attachmentWord_extract _ _ _ ls,left]
  have hRight : extract (extract m M.edges.toList) t.layout.right =
      attachmentWord M.right (extract m t.layout.left) (extract m t.layout.right) := by
    rw [extract_pull M m _ (fun e h => bound e (List.mem_append.mpr (.inr h))),
      attachmentWord_extract _ _ _ rs,right]
  unfold StateTable.atMask
  rw [hRoot,hLeft,hRight]
  split
  · have row := List.all_eq_true.mp hRows (extract m t.layout.left)
      (List.mem_range.mpr (extract_lt _ _))
    have exactCell := beq_iff_eq.mp (List.all_eq_true.mp row (extract m t.layout.right)
      (List.mem_range.mpr (extract_lt _ _)))
    exact (normalize_value w _).symm.trans (congrArg (polynomialValue w) exactCell)
  · rfl

#print axioms attachment_move_value

end Jacobson.Certificate.RootNumerics

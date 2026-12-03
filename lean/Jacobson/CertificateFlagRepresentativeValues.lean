import Jacobson.CertificateFlagStateSymmetry

namespace Jacobson.Certificate.RootNumerics.FeatureSymmetry

def RepresentativeValues (t : StateTable) (g : Group) (entry : Entry)
    (distance : Nat → Nat → Nat) : Prop :=
  ∀ l < 2^g.layout.left.length, ∀ r < 2^g.layout.right.length, distance l r = 0 →
    ∀ w, polynomialValue w (t.atCodes l r) = polynomialValue w (g.atCodes entry l r)

def checkRouting (leftCount rightCount : Nat) (moves : List AttachmentMove)
    (distance : Nat → Nat → Nat) : Bool :=
  (List.range leftCount).all fun l => (List.range rightCount).all fun r =>
    (distance l r == 0) || moves.any fun M =>
      decide (distance (attachmentWord M.left l r) (attachmentWord M.right l r) < distance l r)

def checkRepresentatives (height width : Nat) (distance : Nat → Nat → Nat)
    (representatives : List (Nat × Nat)) : Bool :=
  (List.range height).all fun l => (List.range width).all fun r =>
    (distance l r != 0) || representatives.contains (l,r)

theorem mem_of_zero {height width : Nat} {distance : Nat → Nat → Nat} {reps : List (Nat × Nat)}
    (ok : checkRepresentatives height width distance reps = true)
    {l r : Nat} (hl : l < height) (hr : r < width) (hz : distance l r = 0) : (l,r) ∈ reps := by
  have a := List.all_eq_true.mp ok l (List.mem_range.mpr hl)
  have b := List.all_eq_true.mp a r (List.mem_range.mpr hr)
  simpa [hz] using b

structure CertifiedMove (t : StateTable) (g : Group) (entry : Entry) (M : AttachmentMove) : Prop where
  leftLength : M.left.length = g.layout.left.length
  rightLength : M.right.length = g.layout.right.length
  cells : M.checkRows t (List.range (2^t.layout.left.length)) = true
  features : ∃ swap, checkGroup M g swap = true

private theorem checked_cell (M : AttachmentMove) (t : StateTable)
    (checked : M.checkRows t (List.range (2^t.layout.left.length)) = true)
    (l r : Nat) (hl : l < 2^t.layout.left.length) (hr : r < 2^t.layout.right.length) (w : Nat → ℝ) :
    polynomialValue (fun e => w (M.edges[e]?.getD 0)) (t.atCodes
      (attachmentWord M.left l r) (attachmentWord M.right l r)) =
      polynomialValue w (t.atCodes l r) := by
  have row := List.all_eq_true.mp checked l (List.mem_range.mpr hl)
  have eq := beq_iff_eq.mp (List.all_eq_true.mp row r (List.mem_range.mpr hr))
  simpa only [normalize_value, PoseCompression.relabel_value] using congrArg (polynomialValue w) eq

theorem correct_of_representatives (t : StateTable) (g : Group) (entry : Entry)
    (layout : t.layout = g.layout) (root : t.rootMask = g.rootMask) (matrix : symmetricEntries g entry)
    (moves : List AttachmentMove) (distance : Nat → Nat → Nat)
    (checks : ∀ M ∈ moves, CertifiedMove t g entry M)
    (routing : checkRouting (2^g.layout.left.length) (2^g.layout.right.length) moves distance = true)
    (base : RepresentativeValues t g entry distance) : t.Correct g entry := by
  refine ⟨layout, root, ?_⟩
  let S := Fin (2^g.layout.left.length) × Fin (2^g.layout.right.length)
  let rank (s : S) := distance s.1.val s.2.val
  let lhs (s : S) (w : Nat → ℝ) := polynomialValue w (t.atCodes s.1.val s.2.val)
  let rhs (s : S) (w : Nat → ℝ) := polynomialValue w (g.atCodes entry s.1.val s.2.val)
  have all := values_of_representatives rank lhs rhs
  suffices steps : ∀ s : S, (∀ w, lhs s w = rhs s w) ∨
      ∃ u, rank u < rank s ∧ ∀ w, ∃ v, lhs s w = lhs u v ∧ rhs s w = rhs u v by
    intro l hl r hr w
    exact all steps (⟨l,hl⟩, ⟨r,hr⟩) w
  intro s
  have a := List.all_eq_true.mp routing s.1.val (List.mem_range.mpr s.1.isLt)
  have b := List.all_eq_true.mp a s.2.val (List.mem_range.mpr s.2.isLt)
  obtain first | later := Bool.or_eq_true_iff.mp b
  · exact Or.inl (base _ s.1.isLt _ s.2.isLt (beq_iff_eq.mp first))
  · obtain ⟨M, hm, decreases⟩ := List.any_eq_true.mp later
    have move := checks M hm
    let l := attachmentWord M.left s.1.val s.2.val
    let r := attachmentWord M.right s.1.val s.2.val
    have il : l < 2^g.layout.left.length := by
      rw [← move.leftLength]
      exact word_lt M.left _ _
    have ir : r < 2^g.layout.right.length := by
      rw [← move.rightLength]
      exact word_lt M.right _ _
    refine Or.inr ⟨(⟨l,il⟩, ⟨r,ir⟩), of_decide_eq_true decreases, ?_⟩
    intro w
    refine ⟨fun e => w (M.edges[e]?.getD 0), ?_, ?_⟩
    · exact (checked_cell M t move.cells _ _ (by simpa only [layout] using s.1.isLt)
        (by simpa only [layout] using s.2.isLt) w).symm
    · obtain ⟨swap, geom⟩ := move.features
      have preserved := group_preserved M g swap entry matrix geom _ _ s.1.isLt s.2.isLt w
      rw [PoseCompression.relabel_value] at preserved
      exact preserved.symm

#print axioms correct_of_representatives

end Jacobson.Certificate.RootNumerics.FeatureSymmetry

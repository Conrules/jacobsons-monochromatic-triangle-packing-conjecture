import Jacobson.CertificateFlagFeatureMove

namespace Jacobson.Certificate.RootNumerics.FeatureSymmetry

def checkGroup (M : AttachmentMove) (g : Group) (swap : Bool) : Bool :=
  g.families.all fun item => (item.1.layout == g.layout) && checkMove M item.1 swap

def symmetricEntries (g : Group) (entry : Entry) : Prop :=
  ∀ x ∈ g.families, ∀ i < x.1.dim, ∀ j < x.1.dim, entry x.2 i j = entry x.2 j i

theorem group_preserved (M : AttachmentMove) (g : Group) (swap : Bool) (entry : Entry)
    (matrix : symmetricEntries g entry) (checked : checkGroup M g swap = true)
    (l r : Nat) (hl : l < 2^g.layout.left.length) (hr : r < 2^g.layout.right.length)
    (w : Nat → ℝ) :
    polynomialValue w (relabel M.edges (g.atCodes entry
      (attachmentWord M.left l r) (attachmentWord M.right l r))) =
      polynomialValue w (g.atCodes entry l r) := by
  simp only [PoseCompression.relabel_value, Group.atCodes, RootNumerics.polynomialValue_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  obtain ⟨layout, geometry⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked x hx)
  have eqLayout : x.1.layout = g.layout := beq_iff_eq.mp layout
  have boundL : l < 2^x.1.scheme.left.length := by
    change l < 2^x.1.layout.left.length
    rwa [eqLayout]
  have boundR : r < 2^x.1.scheme.right.length := by
    change r < 2^x.1.layout.right.length
    rwa [eqLayout]
  simpa only [PoseCompression.relabel_value] using
    orient_preserved M x.1 swap (entry x.2) (matrix x hx) geometry g.rootMask l r boundL boundR w

theorem word_lt (bits : List AttachmentBit) (l r : Nat) :
    attachmentWord bits l r < 2^bits.length := by
  induction bits with
  | nil => exact Nat.zero_lt_one
  | cons b bs ih =>
    change (cond (b.read l r) (2*attachmentWord bs l r+1) (2*attachmentWord bs l r)) <
      2^(bs.length+1)
    rw [Nat.pow_succ]
    cases b.read l r <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

/-- A table realizing the rooted matrices inherits the generator symmetry
from the single-side features of those matrices. -/
theorem table_move_of_correct (M : AttachmentMove) (t : StateTable) (g : Group)
    (swap : Bool) (entry : Entry) (correct : t.Correct g entry)
    (matrix : symmetricEntries g entry) (checked : checkGroup M g swap = true)
    (shape : M.shape t.layout = true) (m : Nat) (w : Nat → ℝ) :
    polynomialValue w (relabel M.edges (t.atMask (extract m M.edges.toList))) =
      polynomialValue w (t.atMask m) := by
  apply attachment_move_value_of_cells M t shape _ m w
  obtain ⟨layout, _, cells⟩ := correct
  simp only [AttachmentMove.shape, Bool.and_eq_true_iff, beq_iff_eq] at shape
  obtain ⟨⟨⟨⟨_, left⟩, right⟩, _⟩, _⟩ := shape
  have lsize := congrArg List.length left
  have rsize := congrArg List.length right
  simp only [AttachmentMove.pull, List.length_map, layout] at lsize rsize
  intro l r hl hr wt
  rw [layout] at hl hr
  have il := word_lt M.left l r
  have ir := word_lt M.right l r
  rw [lsize] at il
  rw [rsize] at ir
  rw [PoseCompression.relabel_value, cells _ il _ ir, cells _ hl _ hr]
  simpa only [PoseCompression.relabel_value] using group_preserved M g swap entry matrix checked l r hl hr wt

/-- Extend cell equality from orbit representatives. Every other cell has a
verified move to one with a strictly smaller natural-number rank. -/
theorem values_of_representatives {S : Type} (rank : S → Nat)
    (lhs rhs : S → (Nat → ℝ) → ℝ)
    (step : ∀ s, (∀ w, lhs s w = rhs s w) ∨
      ∃ t, rank t < rank s ∧ ∀ w, ∃ u, lhs s w = lhs t u ∧ rhs s w = rhs t u) :
    ∀ s w, lhs s w = rhs s w := by
  intro s
  induction s using (measure rank).wf.induction with
  | h s ih =>
    rcases step s with done | ⟨t, smaller, move⟩
    · exact done
    · intro w
      obtain ⟨u, left, right⟩ := move w
      exact left.trans ((ih t smaller u).trans right.symm)

#print axioms table_move_of_correct
#print axioms values_of_representatives

end Jacobson.Certificate.RootNumerics.FeatureSymmetry

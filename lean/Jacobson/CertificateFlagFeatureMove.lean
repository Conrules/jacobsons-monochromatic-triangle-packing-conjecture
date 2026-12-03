import Jacobson.CertificateFlagFeatureSymmetry

namespace Jacobson.Certificate.RootNumerics.FeatureSymmetry

private def sideCode (side : Bool) (left right : Nat) : Nat := if side then right else left

private theorem word_one_side (bs : List AttachmentBit) (side : Bool) (l r : Nat)
    (same : bs.all (fun b => b.right == side) = true) :
    attachmentWord bs l r =
      attachmentWord bs (sideCode side l r) (sideCode side l r) := by
  unfold attachmentWord
  congr 1
  apply List.map_congr_left
  intro b hb
  have s := beq_iff_eq.mp (List.all_eq_true.mp same b hb)
  cases side <;> simp [AttachmentBit.read, sideCode, s]

private def edgesOn (f : Family) (side : Bool) : List Nat :=
  if side then f.scheme.right else f.scheme.left

def checkSide (p : Array Nat) (bits : List AttachmentBit) (f : Family) (src dst : Bool) : Bool :=
  (bits.all fun b => b.right == dst) &&
  (List.range (2^(edgesOn f dst).length)).all fun code =>
    decide ((pullFeatures p (f.scheme.featuresAt f.dim (attachmentWord bits code code) src)).Perm
      (f.scheme.featuresAt f.dim code dst))

def checkMove (M : AttachmentMove) (f : Family) (swap : Bool) : Bool :=
  (decide ((pullFactors M.edges f.factor).Perm f.factor) &&
    checkSide M.edges M.left f false swap) && checkSide M.edges M.right f true (!swap)

private theorem side_checked (p : Array Nat) (bits : List AttachmentBit) (f : Family) (src dst : Bool)
    (l r : Nat) (hl : l < 2^f.scheme.left.length) (hr : r < 2^f.scheme.right.length)
    (ok : checkSide p bits f src dst = true) :
    (pullFeatures p (f.scheme.featuresAt f.dim (attachmentWord bits l r) src)).Perm
      (f.scheme.featuresAt f.dim (sideCode dst l r) dst) := by
  obtain ⟨selector, checks⟩ := Bool.and_eq_true_iff.mp ok
  have inRange : sideCode dst l r < 2^(edgesOn f dst).length := by
    cases dst <;> assumption
  rw [word_one_side bits dst l r selector]
  exact of_decide_eq_true (List.all_eq_true.mp checks _ (List.mem_range.mpr inRange))

/-- Geometry is tested one attachment word at a time. The two sides may be
interchanged because the bilinear coefficients are symmetric. -/
theorem orient_preserved (M : AttachmentMove) (f : Family) (swap : Bool)
    (q : Nat → Nat → Int) (symmetric : ∀ i < f.dim, ∀ j < f.dim, q i j = q j i)
    (checked : checkMove M f swap = true)
    (root l r : Nat) (hl : l < 2^f.scheme.left.length) (hr : r < 2^f.scheme.right.length)
    (w : Nat → ℝ) :
    polynomialValue w (relabel M.edges (f.orientAt q root
      (attachmentWord M.left l r) (attachmentWord M.right l r))) =
      polynomialValue w (f.orientAt q root l r) := by
  obtain ⟨first, right⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨factor, left⟩ := Bool.and_eq_true_iff.mp first
  have convertedF := (of_decide_eq_true factor).map (fun x => (monomialValue w x.1, x.2))
  have convertedL := (side_checked M.edges M.left f false swap l r hl hr left).map
    (fun x => (x.1, monomialValue w x.2))
  have convertedR := (side_checked M.edges M.right f true (!swap) l r hl hr right).map
    (fun x => (x.1, monomialValue w x.2))
  rw [PoseCompression.relabel_value, orient_value, orient_value]
  split
  · rw [← pull_factors, ← pull_weighted, ← pull_weighted]
    apply (cell_perm convertedF convertedL convertedR).trans
    cases swap with
    | false => rfl
    | true =>
      apply cell_swap
      intro i hi j hj
      exact symmetric i.1 (weighted_bounded f.scheme w hi) j.1 (weighted_bounded f.scheme w hj)
  · rfl

#print axioms orient_preserved

end Jacobson.Certificate.RootNumerics.FeatureSymmetry

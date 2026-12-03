import Jacobson.CertificateAttachmentCellSemantics
import Jacobson.CertificateRootedPoseCompression
import Jacobson.CertificateRootedFeatureCache

namespace Jacobson.Certificate.RootNumerics.FeatureSymmetry

abbrev Weighted := List (Nat × ℝ)
abbrev Factors := List (ℝ × Int)

def weighted (w : Nat → ℝ) (fs : Features) : Weighted :=
  fs.map fun x => (x.1, monomialValue w x.2)

def factors (w : Nat → ℝ) (p : Polynomial) : Factors :=
  p.map fun x => (monomialValue w x.1, x.2)

def cell (q : Nat → Nat → Int) (f : Factors) (left right : Weighted) : ℝ :=
  (f.map fun a =>
    (right.map fun j => (left.map fun i =>
      (-1 : ℝ) * (a.2 * (q i.1 j.1 : ℝ)) * (a.1 * (i.2 * j.2))).sum).sum).sum

private theorem monomial_append (w : Nat → ℝ) (a b : List Nat) :
    monomialValue w (a ++ b) = monomialValue w a * monomialValue w b := by
  simp [monomialValue]

theorem orient_value (f : Family) (w : Nat → ℝ) (q : Nat → Nat → Int) (root l r : Nat) :
    polynomialValue w (f.orientAt q root l r) =
      if root == f.rootMask then cell q (factors w f.factor)
        (weighted w (f.scheme.featuresAt f.dim l false)) (weighted w (f.scheme.featuresAt f.dim r true))
      else 0 := by
  unfold Family.orientAt
  split
  · simp only [RootNumerics.polynomialValue_flatMap]
    simp only [cell, factors, weighted, polynomialValue,
      List.map_map, Function.comp_def, Flags.sortEdges_eq, monomialValue_sort, monomial_append,
      Int.cast_mul, Int.cast_neg, Int.cast_one]
  · rfl

theorem cell_perm {q : Nat → Nat → Int} {f f' : Factors} {l l' r r' : Weighted}
    (hf : f.Perm f') (hl : l.Perm l') (hr : r.Perm r') :
    cell q f l r = cell q f' l' r' := by
  unfold cell
  have equal {α : Type} {xs ys : List α} (perm : xs.Perm ys) (g : α → ℝ) :
      (xs.map g).sum = (ys.map g).sum := (perm.map g).sum_eq
  simp_rw [equal hf, equal hr, equal hl]

private theorem sum_transpose {α β : Type} (xs : List α) (ys : List β) (f : α → β → ℝ) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.sum_map_add, ih]

theorem cell_swap (q : Nat → Nat → Int) (f : Factors) (l r : Weighted)
    (symm : ∀ i ∈ l, ∀ j ∈ r, q i.1 j.1 = q j.1 i.1) :
    cell q f l r = cell q f r l := by
  unfold cell
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [sum_transpose]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  rw [symm i hi j hj, mul_comm i.2 j.2]

def pullFeatures (p : Array Nat) (fs : Features) : Features :=
  fs.map fun x => (x.1, x.2.map (fun e => p[e]?.getD 0))

def pullFactors (p : Array Nat) (xs : Polynomial) : Polynomial :=
  xs.map fun x => (x.1.map (fun e => p[e]?.getD 0), x.2)

theorem pull_weighted (p : Array Nat) (w : Nat → ℝ) (fs : Features) :
    weighted w (pullFeatures p fs) = weighted (fun e => w (p[e]?.getD 0)) fs := by
  simp only [weighted, pullFeatures, monomialValue, List.map_map, Function.comp_def]

theorem pull_factors (p : Array Nat) (w : Nat → ℝ) (fs : Polynomial) :
    factors w (pullFactors p fs) = factors (fun e => w (p[e]?.getD 0)) fs := by
  simp only [factors, pullFactors, monomialValue, List.map_map, Function.comp_def]

theorem features_bounded (s : Scheme) {x : Nat × List Nat} {d c : Nat} {side : Bool}
    (h : x ∈ s.featuresAt d c side) : x.1 < d := by
  obtain ⟨⟨m,k⟩, _, found⟩ := List.mem_filterMap.mp h
  simp only at found
  split at found
  · rename_i inside
    cases found
    exact inside
  · contradiction

theorem weighted_bounded (s : Scheme) (w : Nat → ℝ) {x : Nat × ℝ} {d c : Nat} {side : Bool}
    (h : x ∈ weighted w (s.featuresAt d c side)) : x.1 < d := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
  exact features_bounded s hy

#print axioms cell_swap

end Jacobson.Certificate.RootNumerics.FeatureSymmetry

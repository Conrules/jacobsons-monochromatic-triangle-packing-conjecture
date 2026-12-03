import Jacobson.PentagonFinite
import Mathlib.Tactic

/-! Pointwise weighted partner inequalities.  The continuous weights range
over all nonnegative real values; no grid is imposed. -/
namespace Jacobson.Pentagon

open scoped BigOperators

private theorem pair_le_sum (z : Vertex → ℝ) (hz : ∀ i, 0 ≤ z i)
    (i j : Vertex) (hij : i ≠ j) :
    z i+z j ≤ ∑ k, z k := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (show ({i,j} : Finset Vertex) ⊆ Finset.univ by simp)
    (fun k _ _ => hz k)
  simpa [hij] using h

private theorem four_le_sum (z : Vertex → ℝ) (hz : ∀ i, 0 ≤ z i)
    (a b c d : Vertex)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    z a+z b+z c+z d ≤ ∑ k, z k := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (show ({a,b,c,d} : Finset Vertex) ⊆ Finset.univ by simp)
    (fun k _ _ => hz k)
  simpa [hab, hac, had, hbc, hbd, hcd, add_assoc] using h

/-- Every bad attachment has two disjoint covering triangles. -/
theorem bad_attachment_weight
    (word : Vertex → Bool) (z : Vertex → ℝ) (w : Vertex → Vertex → ℝ) (W : ℝ)
    (hz : ∀ i, 0 ≤ z i)
    (hcover : ∀ i j, Partner word i j → 1 ≤ z i+z j+w i j)
    (hroot : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d →
      b ≠ c → b ≠ d → c ≠ d → w a b+w c d ≤ W)
    (hbad : ∀ r, ¬ Clone word r) :
    2-W ≤ ∑ i, z i := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,habp,hcdp⟩ :=
    nonclone_has_disjoint_partners word hbad
  have h₁ := hcover a b habp
  have h₂ := hcover c d hcdp
  have h₃ := hroot a b c d hab hac had hbc hbd hcd
  have h₄ := four_le_sum z hz a b c d hab hac had hbc hbd hcd
  linarith

/-- The two star partners bound the nonself attachment sum of a clone. -/
theorem clone_nonself_bound
    (word : Vertex → Bool) (z : Vertex → ℝ) (w : Vertex → Vertex → ℝ)
    (W : ℝ) (r : Vertex)
    (hz : ∀ i, 0 ≤ z i)
    (hcover : ∀ i j, Partner word i j → 1 ≤ z i+z j+w i j)
    (hroot : ∀ i j, i ≠ j → w r i+w r j ≤ W)
    (hclone : Clone word r) :
    (∑ i, z i)-z r ≤ 2*((∑ i, z i)-1+W/2) := by
  obtain ⟨i,j,hij,hir,hjr,hip,hjp⟩ := clone_has_two_partners word r hclone
  have h₁ := hcover r i hip
  have h₂ := hcover r j hjp
  have h₃ := hroot i j hij
  have h₄ := pair_le_sum (fun k => if k = r then 0 else z k)
    (fun k => by split_ifs <;> simp_all) i j hij
  have hsum : ∑ k, (if k = r then 0 else z k) = (∑ k, z k)-z r := by
    calc
      ∑ k, (if k = r then 0 else z k) =
          ∑ k, (z k - if k = r then z k else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        split_ifs <;> simp
      _ = (∑ k, z k)-z r := by rw [Finset.sum_sub_distrib]; simp
  rw [hsum] at h₄
  simp only [hir, hjr, ↓reduceIte] at h₄
  linarith

theorem clone_attachment_weight
    (word : Vertex → Bool) (z : Vertex → ℝ) (w : Vertex → Vertex → ℝ)
    (W : ℝ) (r : Vertex)
    (hz : ∀ i, 0 ≤ z i)
    (hcover : ∀ i j, Partner word i j → 1 ≤ z i+z j+w i j)
    (hroot : ∀ i j, i ≠ j → w r i+w r j ≤ W)
    (hclone : Clone word r) :
    1-W/2 ≤ ∑ i, z i := by
  have h := clone_nonself_bound word z w W r hz hcover hroot hclone
  have hsum := Finset.single_le_sum (fun i _ => hz i) (Finset.mem_univ r)
  linarith

end Jacobson.Pentagon

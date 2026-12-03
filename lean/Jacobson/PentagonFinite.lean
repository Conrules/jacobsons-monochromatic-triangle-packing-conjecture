import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
Finite facts about a pair of complementary five cycles.  All exhaustive
checks below are reduced by the Lean kernel with `decide`.
-/

namespace Jacobson.Pentagon

abbrev Vertex := Fin 5

def red (i j : Vertex) : Bool :=
  decide ((i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val)

def Clone (word : Vertex → Bool) (i : Vertex) : Prop :=
  ∀ j, j ≠ i → word j = red i j

instance (word : Vertex → Bool) (i : Vertex) : Decidable (Clone word i) :=
  inferInstanceAs (Decidable (∀ j, j ≠ i → word j = red i j))

def Partner (word : Vertex → Bool) (i j : Vertex) : Prop :=
  i ≠ j ∧ word i = word j ∧ word i = red i j

instance (word : Vertex → Bool) (i j : Vertex) : Decidable (Partner word i j) :=
  inferInstanceAs (Decidable (i ≠ j ∧ word i = word j ∧ word i = red i j))

theorem red_symmetric : ∀ i j, red i j = red j i := by decide

theorem red_irreflexive : ∀ i, red i i = false := by decide

theorem template_has_no_monochromatic_triangle :
    ∀ i j k : Vertex, i ≠ j → j ≠ k → i ≠ k →
      ¬ (red i j = red i k ∧ red i j = red j k) := by decide

theorem clone_unique :
    ∀ (word : Vertex → Bool) (i j : Vertex),
      Clone word i → Clone word j → i = j := by decide

theorem clone_partner_star :
    ∀ (word : Vertex → Bool) (r i j : Vertex),
      Clone word r → Partner word i j → i = r ∨ j = r := by decide

theorem clone_has_two_partners :
    ∀ (word : Vertex → Bool) (r : Vertex), Clone word r →
      ∃ i j : Vertex, i ≠ j ∧ i ≠ r ∧ j ≠ r ∧
        Partner word r i ∧ Partner word r j := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem nonclone_has_disjoint_partners :
    ∀ word : Vertex → Bool, (∀ r, ¬ Clone word r) →
      ∃ a b c d : Vertex,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        Partner word a b ∧ Partner word c d := by decide

theorem distinct_rows_differ_twice :
    ∀ i j : Vertex, i ≠ j →
      ∃ a b : Vertex,
        a ≠ b ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j ∧
        red i a ≠ red j a ∧ red i b ≠ red j b := by decide

/-- A change at one root cannot change the clone class of a good word. -/
theorem clone_class_preserved
    (word word' : Vertex → Bool) (changed i j : Vertex)
    (hcopy : ∀ v, v ≠ changed → word v = word' v)
    (hi : Clone word i) (hj : Clone word' j) : i = j := by
  by_contra hne
  obtain ⟨a, b, hab, hai, haj, hbi, hbj, ha, hb⟩ :=
    distinct_rows_differ_twice i j hne
  by_cases hac : a = changed
  · have hbc : b ≠ changed := by
      intro h
      exact hab (hac.trans h.symm)
    exact hb ((hi b hbi).symm.trans ((hcopy b hbc).trans (hj b hbj)))
  · exact ha ((hi a hai).symm.trans ((hcopy a hac).trans (hj a haj)))

/-- An edge between two different clone classes with the wrong template
colour makes the second point bad after the first root is replaced. -/
theorem wrong_cross_edge_makes_bad
    (word word' : Vertex → Bool) (changed j : Vertex)
    (hcopy : ∀ v, v ≠ changed → word v = word' v)
    (hj : Clone word j) (hij : changed ≠ j)
    (hwrong : word' changed ≠ red j changed) :
    ∀ k, ¬ Clone word' k := by
  intro k hk
  have hclass : j = k := clone_class_preserved word word' changed j k hcopy hj hk
  subst k
  exact hwrong (hk changed hij)

/-- Same-class points have a common witness in either colour. -/
theorem internal_witnesses :
    ∀ i : Vertex, ∀ color : Bool,
      ∃ j k : Vertex, j ≠ k ∧ j ≠ i ∧ k ≠ i ∧
        red i j = color ∧ red i k = color := by decide

/-- Wrong cross edges have a unique common witness of their own colour. -/
theorem wrong_cross_witness_unique :
    ∀ i j : Vertex, i ≠ j →
      ∃ k : Vertex, (k ≠ i ∧ k ≠ j ∧
        red i k = !red i j ∧ red j k = !red i j) ∧
        ∀ l : Vertex, (l ≠ i ∧ l ≠ j ∧
          red i l = !red i j ∧ red j l = !red i j) → l = k := by decide

theorem clone_word_count :
    (Finset.univ.filter (fun word : Vertex → Bool => ∃ r, Clone word r)).card = 10 := by
  decide

theorem bad_word_count :
    (Finset.univ.filter (fun word : Vertex → Bool => ∀ r, ¬ Clone word r)).card = 22 := by
  decide

/-- For one fixed class, the four wrong-edge witnesses are a permutation
of the four other roots. This is the sharp root charging fact. -/
theorem wrong_cross_witness_injective :
    ∀ i j j' k : Vertex, i ≠ j → i ≠ j' →
      k ≠ i → k ≠ j → k ≠ j' →
      red i k = !red i j → red j k = !red i j →
      red i k = !red i j' → red j' k = !red i j' → j = j' := by decide

end Jacobson.Pentagon

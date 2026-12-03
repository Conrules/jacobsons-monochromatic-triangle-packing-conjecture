import Jacobson.EffectiveSupportEmpirical

namespace Jacobson.EffectiveSupport

private theorem cap_raise_triangle {a b c q d : ℝ}
    (hq : 1/2 ≤ q) (hd : 0 ≤ d)
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (hc₀ : 0 ≤ c)
    (ha : a ≤ q+d) (hb : b ≤ q+d) (hc : c ≤ q+d)
    (h : 1 ≤ a+b+c) :
    1 ≤ min q (a+d) + min q (b+d) + min q (c+d) := by
  by_cases h₁ : q ≤ a+d <;> by_cases h₂ : q ≤ b+d <;> by_cases h₃ : q ≤ c+d <;>
    simp only [min_def, h₁, h₂, h₃, if_true, if_false] <;> linarith

namespace FiniteCover

variable {V : Type*}

/-- Raise each weight by `d`, with a cap of `q` in blue and `1`
in red. A blue weight originally within `d` of the cap can fall
by at most `d`; if two weights in a triangle reach the cap, their
sum is already at least one. -/
noncomputable def raiseToCap (G : FiniteCover V) {q d : ℝ}
    (hq : 1/2 ≤ q) (hq₁ : q ≤ 1) (hd : 0 ≤ d)
    (hcap : ∀ u v, u ≠ v → G.color u v = true → G.weight u v ≤ q+d) : FiniteCover V where
  color := G.color
  weight := fun u v => min (if G.color u v then q else 1) (G.weight u v+d)
  color_symm := G.color_symm
  weight_symm := fun u v => by rw [G.color_symm u v,G.weight_symm u v]
  weight_nonneg := fun u v => le_min
    (by split <;> linarith) (add_nonneg (G.weight_nonneg u v) hd)
  weight_le_one := fun u v => (min_le_left _ _).trans (by split <;> first | exact hq₁ | exact le_rfl)
  triangle := by
    intro u v w huv huw hvw h₁ h₂
    rw [← h₁, ← h₂]
    have h := G.triangle huv huw hvw h₁ h₂
    have ha := G.weight_nonneg u v
    have hb := G.weight_nonneg u w
    have hc := G.weight_nonneg v w
    cases hh : G.color u v with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      exact cap_raise_triangle (by norm_num) hd ha hb hc
        ((G.weight_le_one u v).trans (by linarith))
        ((G.weight_le_one u w).trans (by linarith))
        ((G.weight_le_one v w).trans (by linarith)) h
    | true =>
      simp only [if_true]
      exact cap_raise_triangle hq hd ha hb hc
        (hcap u v huv hh) (hcap u w huw (h₁.symm.trans hh))
        (hcap v w hvw (h₂.symm.trans hh)) h

@[simp] theorem raiseToCap_color
    (G : FiniteCover V) {q d : ℝ}
    (hq : 1/2 ≤ q) (hq₁ : q ≤ 1) (hd : 0 ≤ d)
    (hcap : ∀ u v, u ≠ v → G.color u v = true → G.weight u v ≤ q+d) (u v : V) :
    (G.raiseToCap hq hq₁ hd hcap).color u v = G.color u v := rfl

theorem raiseToCap_blue_le
    (G : FiniteCover V) {q d : ℝ}
    (hq : 1/2 ≤ q) (hq₁ : q ≤ 1) (hd : 0 ≤ d)
    (hcap : ∀ u v, u ≠ v → G.color u v = true → G.weight u v ≤ q+d)
    (u v : V) (hc : G.color u v = true) :
    (G.raiseToCap hq hq₁ hd hcap).weight u v ≤ q := by
  simp [raiseToCap,hc]

theorem raiseToCap_high_iff
    (G : FiniteCover V) {q d : ℝ}
    (hq : 1/2 ≤ q) (hq₁ : q ≤ 1) (hd : 0 ≤ d)
    (hcap : ∀ u v, u ≠ v → G.color u v = true → G.weight u v ≤ q+d)
    (u v : V) :
    1/3 ≤ (G.raiseToCap hq hq₁ hd hcap).weight u v ↔ 1/3-d ≤ G.weight u v := by
  change 1/3 ≤ min (if G.color u v then q else 1) (G.weight u v+d) ↔ _
  have h₀ : 1/3 ≤ (if G.color u v then q else 1) := by split <;> linarith
  rw [le_min_iff, and_iff_right h₀, sub_le_iff_le_add]

theorem raiseToCap_weight_close
    (G : FiniteCover V) {q d : ℝ}
    (hq : 1/2 ≤ q) (hq₁ : q ≤ 1) (hd : 0 ≤ d)
    (hcap : ∀ u v, u ≠ v → G.color u v = true → G.weight u v ≤ q+d)
    (u v : V) (huv : u ≠ v) :
    |(G.raiseToCap hq hq₁ hd hcap).weight u v-G.weight u v| ≤ d := by
  change |min (if G.color u v then q else 1) (G.weight u v+d)-G.weight u v| ≤ d
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le, le_min_iff]
    refine ⟨?_, by linarith⟩
    split
    · rename_i h
      linarith only [hcap u v huv h]
    · linarith only [G.weight_le_one u v, hd]
  · linarith only [min_le_right (if G.color u v then q else 1) (G.weight u v+d)]

end FiniteCover

#print axioms FiniteCover.raiseToCap
#print axioms FiniteCover.raiseToCap_high_iff
#print axioms FiniteCover.raiseToCap_weight_close

end Jacobson.EffectiveSupport

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Jacobson.EffectiveSupport

def variance (x : ℝ) : ℝ := x * (1 - x)

noncomputable def clipped (d x : ℝ) : ℝ := min (x / d) 1

noncomputable def high (x : ℝ) : ℝ := if 1 / 3 ≤ x then 1 else 0

def defect (a b c : ℝ) : ℝ := variance a + variance b + variance c

noncomputable def extraSupport (d a b c : ℝ) : ℝ :=
  clipped d a + clipped d b + clipped d c - 2

noncomputable def highCount (a b c : ℝ) : ℝ := high a + high b + high c

def gamma (q : ℝ) : ℝ := 2 * (1 - q) * (3 * q - 2)

noncomputable def beta (q : ℝ) : ℝ :=
  min (1 / 3 - q * (1 - q) - gamma q / 2)
    (4 / 9 - 2 * q * (1 - q) - gamma q)

theorem defect_eq (a b c : ℝ) (hs : a + b + c = 1) :
    defect a b c = 1 - (a ^ 2 + b ^ 2 + c ^ 2) := by
  unfold defect variance
  nlinarith only [hs]

private theorem cap_at_largest {a b c q : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1)
    (ha : 1 / 2 ≤ a) (haq : a ≤ q) :
    defect a b c ≥ 2 * q * (1 - q) := by
  have h₁ : 2 * a * (1 - a) ≤ defect a b c := by
    calc
      2 * a * (1 - a) = 2 * a * (b + c) := by rw [show 1 - a = b + c by linarith]
      _ ≤ defect a b c := by
        unfold defect variance
        nlinarith only [mul_nonneg hb hc,
          show b * (a + b + c) = b by rw [hs, mul_one],
          show c * (a + b + c) = c by rw [hs, mul_one],
          show a * (a + b + c) = a by rw [hs, mul_one]]
  have h₂ : 0 ≤ (q - a) * (q + a - 1) :=
    mul_nonneg (sub_nonneg.mpr haq) (by linarith only [haq, ha])
  nlinarith only [h₁, h₂]

/-- The minimum defect on the capped unit simplex, including real-valued weights. -/
theorem tightDefectCap {a b c q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1)
    (_hq : 1 / 2 ≤ q) (haq : a ≤ q) (hbq : b ≤ q) (hcq : c ≤ q) :
    defect a b c ≥ 2 * q * (1 - q) := by
  by_cases h₁ : 1 / 2 ≤ a
  · exact cap_at_largest hb hc hs h₁ haq
  by_cases h₂ : 1 / 2 ≤ b
  · have h := cap_at_largest ha hc (show b + a + c = 1 by linarith only [hs]) h₂ hbq
    simpa [defect, add_comm, add_left_comm, add_assoc] using h
  by_cases h₃ : 1 / 2 ≤ c
  · have h := cap_at_largest ha hb (show c + a + b = 1 by linarith only [hs]) h₃ hcq
    simpa [defect, add_comm, add_left_comm, add_assoc] using h
  have ha2 := mul_nonneg ha (show 0 ≤ 1 / 2 - a by linarith only [h₁])
  have hb2 := mul_nonneg hb (show 0 ≤ 1 / 2 - b by linarith only [h₂])
  have hc2 := mul_nonneg hc (show 0 ≤ 1 / 2 - c by linarith only [h₃])
  rw [defect_eq _ _ _ hs]
  nlinarith only [ha2, hb2, hc2, hs, sq_nonneg (q - 1/2)]

theorem highCount_classify {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) :
    highCount a b c = 1 ∨
    (highCount a b c = 2 ∧ a ≤ 2 / 3 ∧ b ≤ 2 / 3 ∧ c ≤ 2 / 3) ∨
    (highCount a b c = 3 ∧ a = 1 / 3 ∧ b = 1 / 3 ∧ c = 1 / 3) := by
  unfold highCount high
  split_ifs
  · right; right
    refine ⟨by norm_num, ?_, ?_, ?_⟩ <;> linarith
  · right; left
    refine ⟨by norm_num, ?_, ?_, ?_⟩ <;> linarith
  · right; left
    refine ⟨by norm_num, ?_, ?_, ?_⟩ <;> linarith
  · left; norm_num
  · right; left
    refine ⟨by norm_num, ?_, ?_, ?_⟩ <;> linarith
  · left; norm_num
  · left; norm_num
  · exfalso; linarith

/-- Every red tight triangle pays for high edges after the first one. -/
theorem redTightBudget {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) :
    (highCount a b c - 1) / 3 ≤ defect a b c := by
  obtain h | ⟨h, h₁, h₂, h₃⟩ | ⟨h, h₁, h₂, h₃⟩ := highCount_classify ha hb hc hs
  · rw [h]
    unfold defect variance
    have ha' : 0 ≤ 1 - a := by linarith
    have hb' : 0 ≤ 1 - b := by linarith
    have hc' : 0 ≤ 1 - c := by linarith
    linarith only [mul_nonneg ha ha', mul_nonneg hb hb', mul_nonneg hc hc']
  · rw [h]
    linarith only [tightDefectCap ha hb hc hs (by norm_num : (1 / 2 : ℝ) ≤ 2 / 3) h₁ h₂ h₃]
  · rw [h, h₁, h₂, h₃]
    norm_num [defect, variance]

private theorem clipped_nonneg {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) :
    0 ≤ clipped d x := le_min (div_nonneg hx hd.le) zero_le_one

private theorem clipped_le_one (d x : ℝ) : clipped d x ≤ 1 := min_le_right _ _

private theorem clipped_le_div (d x : ℝ) : clipped d x ≤ x / d := min_le_left _ _

private theorem clipped_eq_one {d x : ℝ} (hd : 0 < d) (hx : d ≤ x) :
    clipped d x = 1 := min_eq_right ((le_div_iff₀ hd).2 (by linarith only [hx]))

theorem clipped_pair_ge_one {d x y : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : d ≤ x + y) : 1 ≤ clipped d x + clipped d y := by
  by_cases hx' : d ≤ x
  · rw [clipped_eq_one hd hx']
    linarith only [clipped_nonneg hd hy]
  by_cases hy' : d ≤ y
  · rw [clipped_eq_one hd hy']
    linarith only [clipped_nonneg hd hx]
  unfold clipped
  rw [min_eq_left ((div_le_iff₀ hd).2 (by linarith only [hx'])),
    min_eq_left ((div_le_iff₀ hd).2 (by linarith only [hy'])), ← add_div]
  exact (le_div_iff₀ hd).2 (by linarith only [hxy])

private theorem cappedSupport_at_largest {a b c q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1)
    (hq₀ : 9 / 10 ≤ q) (hq₁ : q < 1) (haq : a ≤ q)
    (hab : b ≤ a) (hac : c ≤ a) :
    gamma q * extraSupport (1 - q) a b c ≤ defect a b c - 2 * q * (1 - q) := by
  let d := 1 - q
  have hd : 0 < d := by dsimp [d]; linarith only [hq₁]
  have had : d ≤ a := by dsimp [d]; linarith only [hq₀, hs, hab, hac]
  have hE₁ : extraSupport d a b c ≤ 1 := by
    unfold extraSupport
    linarith only [clipped_le_one d a, clipped_le_one d b, clipped_le_one d c]
  have hg : 0 ≤ 2 * (3 * q - 2) := by linarith only [hq₀]
  change gamma q * extraSupport d a b c ≤ defect a b c - 2 * q * d
  by_cases hm : 2 * q - 1 ≤ a
  · have hE₂ : d * extraSupport d a b c ≤ q - a := by
      have h : extraSupport d a b c ≤ (q - a) / d := by
        unfold extraSupport
        rw [clipped_eq_one hd had]
        have hId : b / d + c / d - 1 = (q - a) / d := by
          apply (eq_div_iff hd.ne').2
          calc
            (b / d + c / d - 1) * d = b + c - d := by ring_nf; field_simp
            _ = q - a := by dsimp [d]; linarith only [hs]
        linarith only [clipped_le_div d b, clipped_le_div d c, hId]
      linarith only [(le_div_iff₀ hd).1 h]
    have ht := cap_at_largest hb hc hs (by linarith only [hq₀, hm] : 1 / 2 ≤ a) (le_refl a)
    have hp : 0 ≤ (q - a) * (a - (2 * q - 1)) :=
      mul_nonneg (sub_nonneg.mpr haq) (sub_nonneg.mpr hm)
    have hm' := mul_le_mul_of_nonneg_left hE₂ hg
    dsimp [d] at hm'
    unfold gamma
    nlinarith only [ht, hp, hm']
  · have hcap : defect a b c ≥ 2 * (2 * q - 1) * (1 - (2 * q - 1)) :=
      tightDefectCap ha hb hc hs (by linarith only [hq₀])
        (le_of_lt (lt_of_not_ge hm)) (by linarith only [hab, hm]) (by linarith only [hac, hm])
    have hgn : 0 ≤ gamma q := by
      unfold gamma
      exact mul_nonneg (by linarith only [hq₁]) (by linarith only [hq₀])
    have hh := mul_le_mul_of_nonneg_left hE₁ hgn
    dsimp [d]
    unfold gamma at hh ⊢
    nlinarith only [hcap, hh]

theorem cappedSupport {a b c q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1)
    (hq₀ : 9 / 10 ≤ q) (hq₁ : q < 1) (haq : a ≤ q) (hbq : b ≤ q) (hcq : c ≤ q) :
    gamma q * extraSupport (1 - q) a b c ≤ defect a b c - 2 * q * (1 - q) := by
  by_cases hab : b ≤ a
  · by_cases hac : c ≤ a
    · exact cappedSupport_at_largest ha hb hc hs hq₀ hq₁ haq hab hac
    · have h := cappedSupport_at_largest hc ha hb (show c + a + b = 1 by linarith only [hs])
        hq₀ hq₁ hcq (by linarith only [hac]) (by linarith only [hab, hac])
      simpa [extraSupport, defect, add_comm, add_left_comm, add_assoc] using h
  · by_cases hbc : c ≤ b
    · have h := cappedSupport_at_largest hb ha hc (show b + a + c = 1 by linarith only [hs])
        hq₀ hq₁ hbq (by linarith only [hab]) hbc
      simpa [extraSupport, defect, add_comm, add_left_comm, add_assoc] using h
    · have h := cappedSupport_at_largest hc ha hb (show c + a + b = 1 by linarith only [hs])
        hq₀ hq₁ hcq (by linarith only [hab, hbc]) (by linarith only [hbc])
      simpa [extraSupport, defect, add_comm, add_left_comm, add_assoc] using h

private theorem support_nonneg_at_large {d a b c : ℝ}
    (hd : 0 < d) (h : d ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : d ≤ b + c) :
    0 ≤ extraSupport d a b c := by
  unfold extraSupport
  rw [clipped_eq_one hd h]
  linarith only [clipped_pair_ge_one hd hb hc hbc]

theorem extraSupport_nonneg {q a b c : ℝ}
    (hq₀ : 9 / 10 ≤ q) (hq₁ : q < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1)
    (haq : a ≤ q) (hbq : b ≤ q) (hcq : c ≤ q) :
    0 ≤ extraSupport (1 - q) a b c := by
  have hd : 0 < 1 - q := by linarith only [hq₁]
  by_cases h₁ : 1 - q ≤ a
  · exact support_nonneg_at_large hd h₁ hb hc (by linarith only [haq, hs])
  by_cases h₂ : 1 - q ≤ b
  · have h := support_nonneg_at_large hd h₂ ha hc (by linarith only [hbq, hs] : 1 - q ≤ a + c)
    simpa [extraSupport, add_comm, add_left_comm, add_assoc] using h
  have h₃ : 1 - q ≤ c := by linarith only [h₁, h₂, hs, hq₀]
  have h := support_nonneg_at_large hd h₃ ha hb (by linarith only [hcq, hs] : 1 - q ≤ a + b)
  simpa [extraSupport, add_comm, add_left_comm, add_assoc] using h

/-- Both kinds of blue-edge count draw on the same variance budget. -/
theorem blueTightBudget {a b c q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1)
    (hq₀ : 9 / 10 ≤ q) (hq₁ : q < 1) (haq : a ≤ q) (hbq : b ≤ q) (hcq : c ≤ q) :
    gamma q * extraSupport (1 - q) a b c + beta q * (highCount a b c - 1)
      ≤ defect a b c - 2 * q * (1 - q) := by
  have hE₁ : extraSupport (1 - q) a b c ≤ 1 := by
    unfold extraSupport
    linarith only [clipped_le_one (1 - q) a, clipped_le_one (1 - q) b, clipped_le_one (1 - q) c]
  have hgn : 0 ≤ gamma q := by
    unfold gamma
    exact mul_nonneg (by linarith only [hq₁]) (by linarith only [hq₀])
  have he := mul_le_mul_of_nonneg_left hE₁ hgn
  obtain h | ⟨h, h₁, h₂, h₃⟩ | ⟨h, h₁, h₂, h₃⟩ := highCount_classify ha hb hc hs
  · rw [h, sub_self, mul_zero, add_zero]
    exact cappedSupport ha hb hc hs hq₀ hq₁ haq hbq hcq
  · rw [h]
    have hc₂ := tightDefectCap ha hb hc hs (by norm_num : (1 / 2 : ℝ) ≤ 2 / 3) h₁ h₂ h₃
    have hb₂ : beta q ≤ 4 / 9 - 2 * q * (1 - q) - gamma q := min_le_right _ _
    nlinarith only [he, hc₂, hb₂]
  · rw [h]
    have hd : defect a b c = 2 / 3 := by rw [h₁, h₂, h₃]; norm_num [defect, variance]
    have hb₂ : beta q ≤ 1 / 3 - q * (1 - q) - gamma q / 2 := min_le_left _ _
    nlinarith only [he, hd, hb₂]

#print axioms redTightBudget
#print axioms blueTightBudget
#print axioms extraSupport_nonneg

end Jacobson.EffectiveSupport

import Jacobson.StationaryReduction
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The product of two positive fee gaps gives a common, strictly positive
normal for every one-sided realizable variation at a single optimum. -/
namespace Jacobson.GapPrice

open Filter Set
open scoped Topology

noncomputable def score (k r b : ℝ) : ℝ := max 0 (k-r) * max 0 (k-b)

theorem score_pos_iff {k r b : ℝ} : 0 < score k r b ↔ r < k ∧ b < k := by
  unfold score
  rw [mul_pos_iff]
  simp [lt_max_iff, max_lt_iff]

/-- A path whose two fees have right-feasible values can be tested against
one and the same normal, the two complementary fee gaps. -/
theorem supporting_direction {k R B dR dB : ℝ} {r b : ℝ → ℝ}
    (hR : R < k) (hB : B < k) (hr : r 0 = R) (hb : b 0 = B)
    (dr : HasDerivAt r dR 0) (db : HasDerivAt b dB 0)
    (hm : ∀ s ∈ Icc (0:ℝ) 1, score k (r s) (b s) ≤ score k R B) :
    0 ≤ (k-B)*dR + (k-R)*dB := by
  let f (s : ℝ) := (k-r s)*(k-b s)
  have der := ((hasDerivAt_const (0:ℝ) k).sub dr).mul
    ((hasDerivAt_const (0:ℝ) k).sub db)
  have hd : HasDerivAt f (-( (k-B)*dR + (k-R)*dB)) 0 := by
    convert der using 1 <;> first | rfl | (simp only [hr,hb,zero_sub,Pi.sub_apply,Pi.mul_apply]; ring)
  have he₁ : ∀ᶠ s in 𝓝[>] (0:ℝ), r s < k :=
    (dr.continuousAt.tendsto.eventually_lt_const (hr ▸ hR)).filter_mono nhdsWithin_le_nhds
  have he₂ : ∀ᶠ s in 𝓝[>] (0:ℝ), b s < k :=
    (db.continuousAt.tendsto.eventually_lt_const (hb ▸ hB)).filter_mono nhdsWithin_le_nhds
  have he₃ : ∀ᶠ s in 𝓝[>] (0:ℝ), s < 1 :=
    (gt_mem_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  have slopes : ∀ᶠ s in 𝓝[>] (0:ℝ), slope f 0 s ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin,he₁,he₂,he₃] with s hs ha hb' hs'
    have hn := hm s ⟨le_of_lt hs,hs'.le⟩
    simp only [score,max_eq_right (sub_nonneg.mpr ha.le),max_eq_right (sub_nonneg.mpr hb'.le),
      max_eq_right (sub_nonneg.mpr hR.le),max_eq_right (sub_nonneg.mpr hB.le)] at hn
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by simpa [f,hr,hb] using hn))
      (sub_nonneg.mpr (le_of_lt hs))
  have hn := le_of_tendsto (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)) slopes
  linarith

end Jacobson.GapPrice

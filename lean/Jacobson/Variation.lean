import Jacobson.LinearPacking

/-! Equalization and the geometric first-order argument, stated for attainable fee pairs. -/

namespace Jacobson.Variation

open Set

abbrev Fee := ℝ × ℝ

noncomputable def moreBlue (s : ℝ) (v : Fee) : Fee :=
  ((1 - s)^2 * v.1, (1 - s)^2 * v.2 + s * (1 - s) + s^2 / 3)

noncomputable def moreRed (s : ℝ) (v : Fee) : Fee :=
  (moreBlue s v.swap).swap

private theorem moreBlue_improves {v : Fee} (hB : 0 ≤ v.2) (hgt : v.2 < v.1) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      max (moreBlue s v).1 (moreBlue s v).2 < v.1 := by
  let s := min (1 / 2 : ℝ) ((v.1 - v.2) / 4)
  have hpos : 0 < s := lt_min (by norm_num) (by linarith)
  have hhalf : s ≤ 1 / 2 := min_le_left _ _
  have hdiff : s ≤ (v.1 - v.2) / 4 := min_le_right _ _
  have hmul : (1 - s)^2 < 1 := by nlinarith [mul_pos hpos (show 0 < 2 - s by linarith)]
  have hR : 0 < v.1 := hB.trans_lt hgt
  refine ⟨s, hpos, by linarith, max_lt_iff.mpr ⟨?_, ?_⟩⟩
  · exact (mul_lt_mul_of_pos_right hmul hR).trans_eq (one_mul _)
  · have hb := mul_le_mul_of_nonneg_right hmul.le hB
    change (1 - s)^2 * v.2 + s * (1 - s) + s^2 / 3 < v.1
    nlinarith [sq_nonneg s]

/-- On any set of nonnegative fee pairs closed under the two augmentations,
a minimizer of the maximum has equal fees. -/
theorem fees_equal_at_minimum {S : Set Fee} {v : Fee}
    (hnonneg : 0 ≤ v.1 ∧ 0 ≤ v.2)
    (hB : ∀ s : ℝ, 0 < s → s < 1 → moreBlue s v ∈ S)
    (hR : ∀ s : ℝ, 0 < s → s < 1 → moreRed s v ∈ S)
    (hmin : ∀ w ∈ S, max v.1 v.2 ≤ max w.1 w.2) :
    v.1 = v.2 := by
  rcases lt_trichotomy v.1 v.2 with h | he | h
  · obtain ⟨s, hs, hs', hh⟩ := moreBlue_improves (v := v.swap) hnonneg.1 h
    have h' := hmin _ (hR s hs hs')
    dsimp [moreRed] at h' hh
    rw [max_eq_right h.le, max_comm] at h'
    exact False.elim (hh.not_ge h')
  · exact he
  · obtain ⟨s, hs, hs', hh⟩ := moreBlue_improves hnonneg.2 h
    have h' := hmin _ (hB s hs hs')
    rw [max_eq_left h.le] at h'
    exact False.elim (hh.not_ge h')

def NegativeQuadrant : Set Fee :=
  Set.Iio 0 ×ˢ Set.Iio 0

/-- The first-order approximation only requires attainability along sufficiently
small positive steps, with a relative error that can be made arbitrarily small. -/
def RealizesDirection (S : Set Fee) (t : ℝ) (d : Fee) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ ∃ w ∈ S,
    |w.1 - (t + s * d.1)| ≤ ε * s ∧ |w.2 - (t + s * d.2)| ≤ ε * s

theorem no_negative_realized_direction {S D : Set Fee} {t : ℝ}
    (hmin : ∀ w ∈ S, t ≤ max w.1 w.2)
    (hD : ∀ d ∈ D, RealizesDirection S t d) :
    Disjoint NegativeQuadrant D := by
  refine Set.disjoint_left.mpr ?_
  intro d hneg hd
  have h1 : d.1 < 0 := hneg.1
  have h2 : d.2 < 0 := hneg.2
  let ε := min (-d.1 / 2) (-d.2 / 2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε + d.1 < 0 := by linarith [min_le_left (-d.1 / 2) (-d.2 / 2)]
  have hε2 : ε + d.2 < 0 := by linarith [min_le_right (-d.1 / 2) (-d.2 / 2)]
  obtain ⟨s, hs, w, hw, ha, hb⟩ := hD d hd ε hε
  have hwa : w.1 < t := by
    have hp := abs_le.mp ha
    nlinarith [mul_neg_of_pos_of_neg hs hε1]
  have hwb : w.2 < t := by
    have hp := abs_le.mp hb
    nlinarith [mul_neg_of_pos_of_neg hs hε2]
  exact (max_lt_iff.mpr ⟨hwa, hwb⟩).not_ge (hmin w hw)

/-- A single nonnegative price supports all directions in the cone.
The disjointness hypothesis concerns one vector of both fees. -/
theorem common_supporting_price {D : Set Fee}
    (hconv : Convex ℝ D) (hzero : (0 : Fee) ∈ D)
    (hscale : ∀ r : ℝ, 0 ≤ r → ∀ d ∈ D, r • d ∈ D)
    (hdis : Disjoint NegativeQuadrant D) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      ∀ d ∈ D, 0 ≤ θ * d.1 + (1 - θ) * d.2 := by
  let U := NegativeQuadrant
  have hc : Convex ℝ U := (convex_Iio 0).prod (convex_Iio 0)
  have ho : IsOpen U := isOpen_Iio.prod isOpen_Iio
  obtain ⟨f, u, hfU, hfD⟩ := geometric_hahn_banach_open hc ho hconv hdis
  have hu : u ≤ 0 := by simpa using hfD 0 hzero
  have hneg : ((-1, -1) : Fee) ∈ U := by exact ⟨by norm_num, by norm_num⟩
  have hnegf : f (-1, -1) < 0 := (hfU _ hneg).trans_le hu
  let a := f (1, 0)
  let b := f (0, 1)
  have form (d : Fee) : f d = a * d.1 + b * d.2 := by
    have h : d.1 • ((1, 0) : Fee) + d.2 • ((0, 1) : Fee) = d := by
      ext <;> simp
    conv_lhs => rw [← h]
    rw [f.map_add, f.map_smul, f.map_smul]
    simp [a, b, mul_comm]
  have ha : 0 ≤ a := by
    apply LinearPacking.nonneg_of_bounded_ray a (f (-1, -1))
    intro r hr
    have hm : ((-1, -1) : Fee) - r • (1, 0) ∈ U := by
      constructor
      · change -1 - r * 1 < 0
        linarith
      · change -1 - r * 0 < 0
        norm_num
    have hh := (hfU _ hm).trans_le hu
    rw [f.map_sub, f.map_smul, smul_eq_mul] at hh
    linarith
  have hb : 0 ≤ b := by
    apply LinearPacking.nonneg_of_bounded_ray b (f (-1, -1))
    intro r hr
    have hm : ((-1, -1) : Fee) - r • (0, 1) ∈ U := by
      constructor
      · change -1 - r * 0 < 0
        norm_num
      · change -1 - r * 1 < 0
        linarith
    have hh := (hfU _ hm).trans_le hu
    rw [f.map_sub, f.map_smul, smul_eq_mul] at hh
    linarith
  have hab : 0 < a + b := by rw [form] at hnegf; dsimp at hnegf; linarith
  have htheta : 1 - a / (a + b) = b / (a + b) := by
    field_simp [ne_of_gt hab]
    ring
  refine ⟨a / (a + b), div_nonneg ha hab.le, (div_le_iff₀ hab).mpr (by linarith), ?_⟩
  intro d hd
  have hfd : 0 ≤ f d := by
    apply LinearPacking.nonneg_of_bounded_ray (f d) u
    intro r hr
    have hh := hfD _ (hscale r hr d hd)
    simpa only [f.map_smul, smul_eq_mul] using hh
  rw [form] at hfd
  rw [htheta, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  exact div_nonneg hfd hab.le

/-- A direction and its opposite give exact stationarity. -/
theorem price_annihilates_two_sided {D : Set Fee} {θ : ℝ}
    (hθ : ∀ d ∈ D, 0 ≤ θ * d.1 + (1 - θ) * d.2)
    {d : Fee} (hd : d ∈ D) (hnd : -d ∈ D) :
    θ * d.1 + (1 - θ) * d.2 = 0 := by
  have hp := hθ d hd
  have hn := hθ (-d) hnd
  change 0 ≤ θ * (-d.1) + (1 - θ) * (-d.2) at hn
  linarith

end Jacobson.Variation


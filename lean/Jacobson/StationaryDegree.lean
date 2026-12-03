import Jacobson.EffectiveSupportIntegral
import Mathlib.Tactic.FieldSimp

/-! Rational price and degree estimates used before the two final exclusions. -/

namespace Jacobson.StationaryDegree

open MeasureTheory Set

noncomputable def c₀ : ℝ := 19999651 / 200000000
noncomputable def a₀ : ℝ := 6197 / 12500
noncomputable def q₀ : ℝ := 6197 / 6303
noncomputable def Λ : ℝ := (15 / 4) * (1 / 5 - 2 * c₀)
noncomputable def lowerDegree : ℝ := c₀ / (1 - a₀)
noncomputable def upperDegree : ℝ := Λ + (1 - Λ) * ((1 / 10) / a₀)
noncomputable def spread : ℝ := 1 - 2 * a₀
noncomputable def degreeError : ℝ := max (1 / 5 - 2 * c₀) ((1 + spread) * Λ)

/-- The padding parameter is uniformly small because the usable capacity
in either color is at least 2/15 in ordered-edge units. -/
theorem padding_parameter_bound {p t : ℝ}
    (htlo : c₀ ≤ t) (hthi : t ≤ 1 / 10)
    (hp : 1 / 3 - t ≤ p) :
    0 ≤ ((1 / 10 - t) / (p - t)) ∧ ((1 / 10 - t) / (p - t)) ≤ Λ := by
  have hden : 2 / 15 ≤ p - t := by linarith
  have hpos : 0 < p - t := by linarith
  refine ⟨div_nonneg (sub_nonneg.mpr hthi) hpos.le, ?_⟩
  rw [div_le_iff₀ hpos]
  have hΛ : 0 ≤ Λ := by norm_num [Λ, c₀]
  have hid : Λ * (2 / 15) = 1 / 10 - c₀ := by norm_num [Λ, c₀]
  have hmul := mul_le_mul_of_nonneg_left hden hΛ
  rw [hid] at hmul
  linarith

/-- The universal variance bound and the capped blue tight-packing measure
force the improved lower bound on the smaller price. -/
theorem price_gt_cutoff {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] (blue : EffectiveSupport.TightWeights ν)
    {h t Vw Vz : ℝ} (hh₁ : h ≤ 1 / 2)
    (ht : c₀ ≤ t) (hMass : ν.real univ = t)
    (hCap : ∀ᵐ x ∂ν, blue.a x ≤ h / (1 - h) ∧
        blue.b x ≤ h / (1 - h) ∧ blue.c x ≤ h / (1 - h))
    (hVar : (∫ x, blue.defectFunction x ∂ν) ≤ Vw)
    (hPad : Vw ≤ Vz + (1 / 5 - 2 * c₀)) (hVz : Vz ≤ 3297 / 1000000) :
    a₀ < h := by
  by_contra! hle
  have hq : h / (1 - h) ≤ q₀ := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - h)]
    norm_num [q₀, a₀] at hle ⊢
    linarith
  have hfloor : ∀ᵐ x ∂ν, 2 * q₀ * (1 - q₀) ≤ blue.defectFunction x := by
    filter_upwards [blue.tight, hCap] with x ht' hc
    exact EffectiveSupport.tightDefectCap ht'.1 ht'.2.1 ht'.2.2.1 ht'.2.2.2
      (by norm_num [q₀]) (hc.1.trans hq) (hc.2.1.trans hq) (hc.2.2.trans hq)
  have hlo := integral_mono_ae (integrable_const (2 * q₀ * (1 - q₀)))
    blue.defect_integrable hfloor
  rw [integral_const, hMass, smul_eq_mul] at hlo
  have hnew := mul_le_mul_of_nonneg_right ht
    (by norm_num [q₀] : 0 ≤ 2 * q₀ * (1 - q₀))
  norm_num [q₀, c₀] at hlo hnew hPad
  linarith

/-- Bounds on the filled degree and the color-symmetric quadratic row. -/
theorem padded_degree_rows {h t A B eR eB : ℝ}
    (hh₀ : a₀ ≤ h) (hh₁ : h ≤ 1 / 2) (ht₀ : c₀ ≤ t) (ht₁ : t ≤ 1 / 10)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (heR : 0 ≤ eR) (heB : 0 ≤ eB) (hE : eR + eB ≤ Λ * (1 - (A + B)))
    (hstationary : h * A + (1 - h) * B = t) :
    let DR := A + eR
    let DB := B + eB
    let D := DR + DB
    lowerDegree ≤ D ∧ D ≤ upperDegree ∧
    (D - lowerDegree) * (D - upperDegree) ≤ 0 ∧
    (D - 1 / 5)^2 - spread^2 * (DR - DB)^2 ≤
      degreeError * (2 * spread * upperDegree + degreeError) := by
  let DR := A + eR
  let DB := B + eB
  let D := DR + DB
  have hapos : 0 < a₀ := by norm_num [a₀]
  have haone : 0 < 1 - a₀ := by norm_num [a₀]
  have hΛ : 0 ≤ Λ ∧ Λ ≤ 1 := by norm_num [Λ, c₀]
  have hk : 0 ≤ spread := by norm_num [spread, a₀]
  have hdeg₀ : c₀ / (1 - a₀) ≤ A + B := by
    rw [div_le_iff₀ haone]
    have h₁ := mul_nonneg (show 0 ≤ 1 - a₀ - h by
      have : a₀ ≤ 1 / 2 := by norm_num [a₀]
      linarith) hA
    have h₂ := mul_nonneg (sub_nonneg.mpr hh₀) hB
    nlinarith
  have hdeg₁ : A + B ≤ (1 / 10) / a₀ := by
    rw [le_div_iff₀ hapos]
    have h₁ := mul_nonneg (sub_nonneg.mpr hh₀) hA
    have h₂ := mul_nonneg (show 0 ≤ 1 - h - a₀ by
      have : a₀ ≤ 1 / 2 := by norm_num [a₀]
      linarith) hB
    nlinarith
  have hD₀ : lowerDegree ≤ D := by dsimp only [D, DR, DB, lowerDegree]; linarith
  have hD₁ : D ≤ upperDegree := by
    have hm := mul_le_mul_of_nonneg_left hdeg₁ (sub_nonneg.mpr hΛ.2)
    dsimp only [D, DR, DB, upperDegree]
    nlinarith
  have hbox := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hD₀) (sub_nonpos.mpr hD₁)
  refine ⟨hD₀, hD₁, hbox, ?_⟩
  let d := 1 - 2 * h
  let Δ := 1 / 5 - 2 * t
  let err := (1 - d) * eR + (1 + d) * eB - Δ
  have hd₀ : 0 ≤ d := by dsimp [d]; linarith
  have hd₁ : d ≤ spread := by dsimp [d, spread]; linarith
  have hdle : d ≤ 1 := hd₁.trans (by norm_num [spread, a₀])
  have hΔ₀ : 0 ≤ Δ := by dsimp [Δ]; linarith
  have hΔ₁ : Δ ≤ 1 / 5 - 2 * c₀ := by dsimp [Δ]; linarith
  have hE' : eR + eB ≤ Λ := by
    have hm := mul_nonneg hΛ.1 (add_nonneg hA hB)
    nlinarith
  have hε₀ : 0 ≤ degreeError := by
    have hm := le_max_left (1 / 5 - 2 * c₀) ((1 + spread) * Λ)
    have hh : 0 ≤ 1 / 5 - 2 * c₀ := by norm_num [c₀]
    exact hh.trans hm
  have hErr : |err| ≤ degreeError := by
    rw [abs_le]
    constructor
    · have h₁ := mul_nonneg (sub_nonneg.mpr hdle) heR
      have h₂ := mul_nonneg (by linarith : 0 ≤ 1 + d) heB
      have h₃ := le_max_left (1 / 5 - 2 * c₀) ((1 + spread) * Λ)
      dsimp only [degreeError] at *
      dsimp only [err]
      linarith
    · have h₁ := mul_le_mul_of_nonneg_right (show 1 - d ≤ 1 + spread by linarith) heR
      have h₂ := mul_le_mul_of_nonneg_right (show 1 + d ≤ 1 + spread by linarith) heB
      have h₃ := mul_le_mul_of_nonneg_left hE' (show 0 ≤ 1 + spread by linarith)
      have h₄ := le_max_right (1 / 5 - 2 * c₀) ((1 + spread) * Λ)
      dsimp only [degreeError] at *
      dsimp only [err]
      nlinarith
  have hDR : 0 ≤ DR := add_nonneg hA heR
  have hDB : 0 ≤ DB := add_nonneg hB heB
  have hdiff : |DR - DB| ≤ upperDegree := by
    rw [abs_le]
    change DR + DB ≤ upperDegree at hD₁
    constructor <;> linarith
  have hid : D - 1 / 5 = d * (DR - DB) + err := by
    dsimp [D, DR, DB, d, err, Δ]
    nlinarith
  have hbound : |D - 1 / 5| ≤ spread * |DR - DB| + degreeError := by
    rw [hid]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_of_nonneg hd₀]
      exact add_le_add (mul_le_mul_of_nonneg_right hd₁ (abs_nonneg _)) hErr)
  have hsq := mul_self_le_mul_self (abs_nonneg _) hbound
  have hm := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 2 * spread * degreeError by positivity)
  have abs_sq (x : ℝ) : |x| * |x| = x^2 := by
    rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _), pow_two]
  rw [abs_sq] at hsq
  have habs := abs_sq (DR - DB)
  change (D - 1 / 5)^2 - spread^2 * (DR - DB)^2 ≤ _
  nlinarith only [hsq, hm, habs, congrArg (fun x : ℝ => spread^2 * x) habs]

/-- The degree correction used in the root replacement branch. -/
theorem degree_defect_anchor {h A B t : ℝ} (hlo : 12500 / 25091 ≤ h) (hhi : h ≤ 1 / 2)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : t ≤ 1 / 10)
    (heq : h * A + (1 - h) * B = t) :
    |A + B - 2 * t| ≤ 728 / 1000000 := by
  have hpos : 0 < h := by linarith
  have hsum : A + B ≤ (1 / 10) / (12500 / 25091) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 12500 / 25091)]
    have hr := mul_nonneg (sub_nonneg.mpr hlo) ha
    have hs := mul_nonneg (show 0 ≤ 1 - h - 12500 / 25091 by linarith) hb
    nlinarith
  have hid : A + B - 2 * t = (1 - 2 * h) * (A - B) := by nlinarith
  have hdiff : |A - B| ≤ A + B := by rw [abs_le]; constructor <;> linarith
  have hcoef : 0 ≤ 1 - 2 * h := by linarith
  rw [hid, abs_mul, abs_of_nonneg hcoef]
  calc
    (1 - 2 * h) * |A - B| ≤
        (1 - 2 * (12500 / 25091)) * ((1 / 10) / (12500 / 25091)) := by
      exact mul_le_mul (by linarith) (hdiff.trans hsum)
        (abs_nonneg _) (by norm_num)
    _ = _ := by norm_num

end Jacobson.StationaryDegree


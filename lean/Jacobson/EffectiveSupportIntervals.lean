import Jacobson.EffectiveSupport

namespace Jacobson.EffectiveSupport

/-- The parts of the effective-support comparison coming from the five good classes. -/
structure Geometry (T b R S s : ℝ) : Prop where
  T_nonneg : 0 ≤ T
  b_nonneg : 0 ≤ b
  b_le_one : b ≤ 1
  R_nonneg : 0 ≤ R
  S_nonneg : 0 ≤ S
  radicand_nonneg : 0 ≤ R - S^2 / 5
  cauchy : (1 - b) / 5 * S ≤ R + √((√T + √(4/5) * b)^2 * (R - S^2/5))
  support_lower : 2/5 * (1-b)^2 - R - S^2/4 ≤ s

/-- Uniform weakened scalar budgets for the two parameter pairs in the proof. -/
private structure ScalarConditions (r T b R S s : ℝ) : Prop where
  geometry : Geometry T b R S s
  r_nonneg : 0 ≤ r
  r_le_one : r ≤ 1
  T_upper : T ≤ 0.0021*r
  bad_upper : b * (1/5-√(4/5*T)) ≤ 0.0021*r - T
  red_upper : R ≤ 1/10 + 0.002*r
  support_upper : s ≤ 1/5 + 0.025*(1-r)

private theorem capBox {r T b R S s : ℝ}
    (h : ScalarConditions r T b R S s)
    (rlo rhi tlo thi sq₁ sq₂ B C : ℝ)
    (hrlo : rlo ≤ r) (hrhi : r ≤ rhi) (htlo : tlo ≤ T) (hthi : T ≤ thi)
    (hsq₁ : 0 ≤ sq₁) (hsq₁₂ : 4/5 * thi ≤ sq₁^2)
    (hsq₂ : 0 ≤ sq₂) (hsq₂₂ : thi ≤ sq₂^2)
    (hA : 0 < 1/5 - sq₁)
    (hB₁ : B ≤ 1)
    (hBcap : 0.0021*rhi - tlo ≤ B * (1/5 - sq₁))
    (hC : 0 ≤ C)
    (hMC : 0 < (1-B)/5*C - (1/10 + 0.002*rhi))
    (hCauchyComp : (sq₂ + 0.895 * B)^2 * ((1/10 + 0.002*rhi) - C^2/5) <
      ((1-B)/5*C - (1/10 + 0.002*rhi))^2)
    (hgap : 1/5 + 0.025*(1-rlo) <
      2/5*(1-B)^2 - (1/10+0.002*rhi) - C^2/4) : False := by
  let R₀ := 1/10 + 0.002*rhi
  let M := (1-B)/5
  have hR₀ : R ≤ R₀ := by
    dsimp [R₀]
    linarith only [h.red_upper, hrhi]
  have hs₁ : √(4/5*T) ≤ sq₁ := (Real.sqrt_le_left hsq₁).2 (by linarith only [hthi, hsq₁₂])
  have hs₂ : √T ≤ sq₂ := (Real.sqrt_le_left hsq₂).2 (hthi.trans hsq₂₂)
  have hs₃ : √(4/5 : ℝ) ≤ 0.895 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hbA := mul_le_mul_of_nonneg_left (show 1/5-sq₁ ≤ 1/5-√(4/5*T) by linarith only [hs₁])
    h.geometry.b_nonneg
  have hBUp : b ≤ B := by
    apply (mul_le_mul_iff_right₀ hA).mp
    linarith only [hbA, h.bad_upper, hBcap, hrhi, htlo]
  have hM : 0 ≤ M := by dsimp [M]; linarith only [hB₁]
  have hMp : M ≤ (1-b)/5 := by dsimp [M]; linarith only [hBUp]
  have hSUp : S < C := by
    by_contra! hCS
    have hC₂ : C^2 ≤ S^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hCS) (show 0 ≤ C + S by linarith only [hC, hCS])]
    have hMC_S : M*C ≤ (1-b)/5*S := by
      exact (mul_le_mul_of_nonneg_left hCS hM).trans
        (mul_le_mul_of_nonneg_right hMp h.geometry.S_nonneg)
    have hW₀ : 0 ≤ √T + √(4/5)*b :=
      add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) h.geometry.b_nonneg)
    have hW : √T + √(4/5)*b ≤ sq₂ + 0.895*B := by
      have hprod := (mul_le_mul_of_nonneg_right hs₃ h.geometry.b_nonneg).trans
        (mul_le_mul_of_nonneg_left hBUp (show (0:ℝ) ≤ 0.895 by norm_num))
      linarith only [hprod, hs₂]
    have hW₂ : (√T + √(4/5)*b)^2 ≤ (sq₂ + 0.895*B)^2 := by
      have hp := mul_nonneg (sub_nonneg.mpr hW)
        (show 0 ≤ (sq₂ + 0.895*B) + (√T + √(4/5)*b) by linarith only [hW₀, hW])
      nlinarith only [hp]
    have hrad : R-S^2/5 ≤ R₀-C^2/5 := by linarith only [hR₀, hC₂]
    have hmul := mul_le_mul hW₂ hrad h.geometry.radicand_nonneg (sq_nonneg _)
    have h₁ := Real.sqrt_le_sqrt hmul
    have h₂ : √((sq₂ + 0.895*B)^2 * (R₀-C^2/5)) < M*C-R₀ :=
      (Real.sqrt_lt' hMC).2 hCauchyComp
    linarith only [h.geometry.cauchy, hR₀, hMC_S, h₁, h₂]
  have hb₂ : (1-B)^2 ≤ (1-b)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hBUp) (show 0 ≤ (1-B)+(1-b) by
      linarith only [hB₁, h.geometry.b_le_one])]
  have hS₂ : S^2 ≤ C^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hSUp.le)
      (add_nonneg h.geometry.S_nonneg hC)]
  dsimp [R₀] at hR₀
  linarith only [hgap, h.geometry.support_lower, h.support_upper, hb₂, hR₀, hS₂, hrlo]

private theorem excludeScalarConditions {r T b R S s : ℝ}
    (h : ScalarConditions r T b R S s) : False := by
  have _ := h.r_nonneg
  have _ := h.r_le_one
  have _ := h.geometry.T_nonneg
  have _ := h.T_upper
  by_cases hr₁ : r ≤ 1/3
  · by_cases ht₁ : T ≤ (7/30000 : ℝ)
    · apply capBox h 0 (1/3) 0 (7/30000) 0.013663 0.015276 0.003757 0.525187 <;>
        first | assumption | linarith
    · by_cases ht₂ : T ≤ (14/30000 : ℝ)
      · apply capBox h 0 (1/3) (7/30000) (14/30000) 0.019322 0.021603 0.002583 0.529928 <;>
          first | assumption | linarith
      · apply capBox h 0 (1/3) (14/30000) (21/30000) 0.023665 0.026458 0.001324 0.532984 <;>
          first | assumption | linarith
  · by_cases hr₂ : r ≤ 2/3
    · by_cases ht₁ : T ≤ (14/30000 : ℝ)
      · apply capBox h (1/3) (2/3) 0 (14/30000) 0.019322 0.021603 0.007749 0.540419 <;>
          first | assumption | linarith
      · by_cases ht₂ : T ≤ (28/30000 : ℝ)
        · apply capBox h (1/3) (2/3) (14/30000) (28/30000) 0.027326 0.030551 0.005406 0.545778 <;>
            first | assumption | linarith
        · apply capBox h (1/3) (2/3) (28/30000) (42/30000) 0.033467 0.037417 0.002803 0.548688 <;>
            first | assumption | linarith
    · by_cases ht₁ : T ≤ (21/30000 : ℝ)
      · apply capBox h (2/3) 1 0 (21/30000) 0.023665 0.026458 0.01191 0.554002 <;>
          first | assumption | linarith
      · by_cases ht₂ : T ≤ (42/30000 : ℝ)
        · apply capBox h (2/3) 1 (21/30000) (42/30000) 0.033467 0.037417 0.008407 0.559325 <;>
            first | assumption | linarith
        · apply capBox h (2/3) 1 (42/30000) (63/30000) 0.040988 0.045826 0.004403 0.56157 <;>
            first | assumption | linarith

noncomputable def baseCost : ℝ := 19999651/200000000

noncomputable def excess (q U : ℝ) : ℝ := U + 1/5 - 2*baseCost - 2*q*(1-q)*baseCost

/-- The input inequalities used for the effective blue support comparison. -/
structure FinalBudgets (q U Y T b R S s : ℝ) : Prop where
  geometry : Geometry T b R S s
  Y_nonneg : 0 ≤ Y
  Y_cap : Y ≤ excess q U
  T_cap : T ≤ (excess q U-Y) / beta q
  bad_cap : b * (1/5-√(4/5*T)) ≤ (excess q U-Y) / beta q - T
  red_cap : R ≤ 1/10 + 3*(excess q U-Y)
  support_cap : s ≤ 1/5 + Y / gamma q

private theorem exclusion_of_budget {q U Y T b R S s : ℝ}
    (h : FinalBudgets q U Y T b R S s)
    (hX : 0 < excess q U)
    (he : excess q U / beta q ≤ 0.0021)
    (hR : 3*excess q U ≤ 0.002)
    (hY : excess q U / gamma q ≤ 0.025) : False := by
  let X := excess q U
  let r := (X-Y)/X
  have hYle : Y ≤ X := h.Y_cap
  have hr₀ : 0 ≤ r := div_nonneg (sub_nonneg.mpr hYle) hX.le
  have hr₁ : r ≤ 1 := (div_le_iff₀ hX).2 (by linarith only [h.Y_nonneg])
  have hrX : r * X = X-Y := (div_mul_cancel₀ _ hX.ne')
  have hmove (den : ℝ) : (X-Y)/den = r*(X/den) := by
    rw [← hrX, mul_div_assoc]
  have hY' : Y / gamma q = (1-r)*(X / gamma q) := by
    have ht : Y = (1-r)*X := by linarith only [hrX]
    rw [← mul_div_assoc, ← ht]
  apply excludeScalarConditions (r := r) (T := T) (b := b) (R := R) (S := S) (s := s)
  have hT' := h.T_cap
  have hb' := h.bad_cap
  have hs' := h.support_cap
  change T ≤ (X-Y)/beta q at hT'
  change b*(1/5-√(4/5*T)) ≤ (X-Y)/beta q - T at hb'
  rw [hmove] at hT' hb'
  rw [hY'] at hs'
  have hT := mul_le_mul_of_nonneg_left he hr₀
  have hR' := mul_le_mul_of_nonneg_left hR hr₀
  have hY'' := mul_le_mul_of_nonneg_left hY (sub_nonneg.mpr hr₁)
  refine ⟨h.geometry, hr₀, hr₁, ?_, ?_, ?_, ?_⟩
  · linarith only [hT', hT]
  · linarith only [hb', hT]
  · have hh := h.red_cap
    change R ≤ 1/10+3*(X-Y) at hh
    rw [← hrX] at hh
    linarith only [hh, hR']
  · linarith only [hs', hY'']

/-- Use the same certified scalar boxes for any cap and variance with
the three required effective-support budgets. -/
theorem exclusion_of_parameter_budget {q U Y T b R S s : ℝ}
    (h : FinalBudgets q U Y T b R S s)
    (hX : 0 < excess q U) (he : excess q U / beta q ≤ 0.0021)
    (hR : 3*excess q U ≤ 0.002) (hY : excess q U / gamma q ≤ 0.025) : False :=
  exclusion_of_budget h hX he hR hY

/-- The first application of the joint effective-support budget. -/
theorem excludeAt4966 {Y T b R S s : ℝ}
    (h : FinalBudgets (2483/2517) (3297/1000000) Y T b R S s) : False := by
  apply exclusion_of_budget h <;> norm_num [excess, baseCost, beta, gamma, min_def]

/-- The stronger application after the degree-localized variance certificate. -/
theorem excludeAt4982 {Y T b R S s : ℝ}
    (h : FinalBudgets (2491/2509) (219/125000) Y T b R S s) : False := by
  apply exclusion_of_budget h <;> norm_num [excess, baseCost, beta, gamma, min_def]

#print axioms excludeAt4966
#print axioms excludeAt4982

end Jacobson.EffectiveSupport

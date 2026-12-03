import Jacobson.PentagonLocalParameters

namespace Jacobson.Pentagon
noncomputable section
set_option maxHeartbeats 4000000

/-- Scaling and replacing the fixed lower class size by the actual
smallest class preserves both the capacity reserve and mass payment. -/
theorem scaled_hard_conditions (n S b W s₀ a₀ g₀ γ H δ β : ℝ)
    (hn : 0 < n) (hs : 0 < s₀) (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (hS : s₀*n ≤ S) (hA : 0 ≤ a₀*n-b) (hδ : 0 ≤ δ)
    (hden : 0 < s₀-2*β*(g₀-b/n))
    (hreserve : 0 < 1-β*(a₀-b/n)/(s₀-2*β*(g₀-b/n))-(b/n)/s₀)
    (hpayment : 0 < 2*((3/10:ℝ)*(γ-H)/a₀-(δ+(H-b/n)^2)/s₀^2)-(b/n)/s₀)
    (hW : W ≤ δ*n^2+(H*n-b)^2) :
    2*β*(g₀*n-b)/S < 1 ∧
      ((a₀*n-b)/S)*β/(1-2*β*(g₀*n-b)/S)+b/S ≤ 1 ∧
      b ≤ 2*S*((3/10:ℝ)*((γ-H)/a₀)-W/S^2) := by
  let bn := b/n
  let D := δ+(H-bn)^2
  let η := (3/10:ℝ)*(γ-H)/a₀-D/s₀^2
  have hbEq : b = bn*n := (div_mul_cancel₀ _ hn.ne').symm
  have hbn : 0 ≤ bn := div_nonneg hb hn.le
  have hD : 0 ≤ D := add_nonneg hδ (sq_nonneg _)
  have hS₀ : 0 < s₀*n := mul_pos hs hn
  have hSpos : 0 < S := hS₀.trans_le hS
  have hL : 0 < s₀*n-2*β*(g₀*n-b) := by
    have hh := mul_pos hden hn
    change 0 < (s₀-2*β*(g₀-bn))*n at hh
    rw [hbEq]
    nlinarith only [hh]
  have hdenS : 0 < S-2*β*(g₀*n-b) := by linarith only [hS,hL]
  have hLoss : 2*β*(g₀*n-b)/S < 1 := (div_lt_one hSpos).2 (by linarith only [hdenS])
  refine ⟨hLoss,?_,?_⟩
  · have hRatio :
        ((a₀*n-b)/S)*β/(1-2*β*(g₀*n-b)/S)+b/S =
          β*(a₀*n-b)/(S-2*β*(g₀*n-b))+b/S := by
      field_simp [hSpos.ne',hdenS.ne',ne_of_gt (sub_pos.mpr hLoss)]
      <;> ring
    rw [hRatio]
    have h₁ : β*(a₀*n-b)/(S-2*β*(g₀*n-b)) ≤
        β*(a₀*n-b)/(s₀*n-2*β*(g₀*n-b)) :=
      div_le_div_of_nonneg_left (mul_nonneg hβ hA) hL (by linarith only [hS])
    have h₂ := div_le_div_of_nonneg_left hb hS₀ hS
    have hScale : β*(a₀*n-b)/(s₀*n-2*β*(g₀*n-b))+b/(s₀*n) =
        β*(a₀-bn)/(s₀-2*β*(g₀-bn))+bn/s₀ := by
      have he₁ : a₀*n-b = (a₀-bn)*n := by rw [hbEq]; ring
      have he₂ : s₀*n-2*β*(g₀*n-b) = (s₀-2*β*(g₀-bn))*n := by rw [hbEq]; ring
      rw [he₁,he₂,hbEq]
      field_simp [hn.ne',hs.ne',hden.ne']
    change 0 < 1-β*(a₀-bn)/(s₀-2*β*(g₀-bn))-bn/s₀ at hreserve
    linarith only [h₁,h₂,hScale,hreserve]
  · have hW' : W ≤ D*n^2 := by
      have he : δ*n^2+(H*n-b)^2 = D*n^2 := by rw [hbEq]; dsimp [D]; ring
      simpa only [he] using hW
    have hSq : (s₀*n)^2 ≤ S^2 := by nlinarith only [hS,hSpos,hS₀]
    have hWNorm : W/S^2 ≤ D/s₀^2 := by
      calc
        _ ≤ (D*n^2)/S^2 := div_le_div_of_nonneg_right hW' (sq_nonneg S)
        _ ≤ (D*n^2)/(s₀*n)^2 :=
          div_le_div_of_nonneg_left (mul_nonneg hD (sq_nonneg n)) (sq_pos_of_pos hS₀) hSq
        _ = _ := by field_simp [hn.ne',hs.ne']
    have hPay₀ : bn ≤ 2*s₀*η := by
      change 0 < 2*η-bn/s₀ at hpayment
      have hh : bn/s₀ ≤ 2*η := by linarith only [hpayment]
      have hh' := (div_le_iff₀ hs).1 hh
      nlinarith only [hh']
    have hη : 0 ≤ η := by nlinarith only [hPay₀,hbn,hs]
    calc
      b = bn*n := hbEq
      _ ≤ (2*s₀*η)*n := mul_le_mul_of_nonneg_right hPay₀ hn.le
      _ = (s₀*n)*(2*η) := by ring
      _ ≤ S*(2*η) := mul_le_mul_of_nonneg_right hS (mul_nonneg (by norm_num) hη)
      _ = 2*S*η := by ring
      _ ≤ 2*S*((3/10:ℝ)*((γ-H)/a₀)-W/S^2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp [η]
        rw [show (3/10:ℝ)*((γ-H)/a₀) = (3/10:ℝ)*(γ-H)/a₀ by ring]
        linarith only [hWNorm]

end
end Jacobson.Pentagon

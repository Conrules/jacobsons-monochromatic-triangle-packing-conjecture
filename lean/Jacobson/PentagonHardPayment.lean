import Mathlib.Tactic

namespace Jacobson.Pentagon
open scoped BigOperators
noncomputable section

theorem five_square_lower_at_coordinate (a : Fin 5 → ℝ) (N s : ℝ) (i : Fin 5)
    (hsum : ∑ j,a j = N) (hi : a i = s) :
    s^2+(N-s)^2/4 ≤ ∑ j,(a j)^2 := by
  let k := (N-s)/4
  let E := (Finset.univ : Finset (Fin 5)).erase i
  have hcard : (E.card:ℝ) = 4 := by simp [E]
  have hlin := Finset.sum_erase_add Finset.univ a (Finset.mem_univ i)
  have hquad := Finset.sum_erase_add Finset.univ (fun j => (a j)^2) (Finset.mem_univ i)
  change (∑ j ∈ E,a j)+a i = ∑ j,a j at hlin
  change (∑ j ∈ E,(a j)^2)+(a i)^2 = ∑ j,(a j)^2 at hquad
  rw [hsum,hi] at hlin
  rw [hi] at hquad
  have hvar : 0 ≤ ∑ j ∈ E,(a j-k)^2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexpand : (∑ j ∈ E,(a j-k)^2) =
      (∑ j ∈ E,(a j)^2)-2*k*(∑ j ∈ E,a j)+4*k^2 := by
    calc
      _ = ∑ j ∈ E,((a j)^2-(2*k)*a j+k^2) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,
          ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,hcard]
  rw [hexpand] at hvar
  have hlin' : (∑ j ∈ E,a j) = N-s := by linarith only [hlin]
  rw [hlin'] at hvar
  dsimp [k] at hvar
  nlinarith only [hvar,hquad]

/-- The squared class deviations pay for the deficit caused by scaling
the bad-vertex construction with the smallest good class. -/
theorem hard_branch_mass_payment (a : Fin 5 → ℝ) (N b s η : ℝ) (i : Fin 5)
    (hsum : ∑ j,a j = N) (hi : a i = s) (hb : 0 ≤ b)
    (hpay : b ≤ 2*s*η) :
    (N+b)^2/10-N/2 ≤
      (∑ j,(a j)^2)/2-N/2+b*s*(1+η) := by
  have hsq := five_square_lower_at_coordinate a N s i hsum hi
  have hp := mul_le_mul_of_nonneg_left hpay hb
  have hcomplete := sq_nonneg (5*s-N+4*b)
  nlinarith only [hsq,hp,hcomplete]

end
end Jacobson.Pentagon

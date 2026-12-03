import Jacobson.PentagonCyclicAllocation
import Jacobson.PentagonAllocation
import Mathlib.Tactic

/-! The uniform 773/1000 cross-edge load for every allowed real density
vector and every pair of normalized internal degrees. -/
namespace Jacobson.Pentagon
open scoped BigOperators

theorem beta773_cross_load_all_densities
    (p : Fin 5 → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hcap : (∑ i, p i) ≤ (11/4 : ℝ)) :
    ∃ t : Fin 5 → ℝ, (∀ i, 0 < t i ∧ t i < 1) ∧
      ∀ i (x y : ℝ), 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        t i*x*(1+(109/200 : ℝ)*(p (i+1)-y))+
          (1-t (i+1))*y*(1+(109/200 : ℝ)*(p i-x)) ≤ (773/1000 : ℝ) := by
  obtain ⟨t,ht⟩ := beta773_all_densities p hp hcap
  refine ⟨t,fun i => ⟨(ht i).1,(ht i).2.1⟩,?_⟩
  intro i x y hx hx1 hy hy1
  have h10 : t i*(1+(109/200 : ℝ)*p (i+1)) ≤ (773/1000 : ℝ) := by
    convert (ht i).2.2.1 using 1 <;> dsimp [cyclicDensityB] <;> ring
  have h01 : (1-t (i+1))*(1+(109/200 : ℝ)*p i) ≤ (773/1000 : ℝ) := by
    convert (ht i).2.2.2.1 using 1 <;> dsimp [cyclicDensityB] <;> ring
  have h11 :
      t i*(1-(109/200 : ℝ)+(109/200 : ℝ)*p (i+1))+
      (1-t (i+1))*(1-(109/200 : ℝ)+(109/200 : ℝ)*p i) ≤ (773/1000 : ℝ) := by
    convert (ht i).2.2.2.2 using 1 <;> dsimp [cyclicDensityA] <;> ring
  exact cross_load_from_corners x y (t i) (t (i+1)) (p i) (p (i+1))
    (109/200) (773/1000) hx hx1 hy hy1 (by norm_num) h10 h01 h11

/-- The same proportions control both directional contributions for
every pair of part-size ratios bounded by R. -/
theorem beta773_unequal_cross_load_all_densities
    (p : Fin 5 → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hcap : (∑ i, p i) ≤ (11/4 : ℝ))
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ t : Fin 5 → ℝ, (∀ i, 0 < t i ∧ t i < 1) ∧
      ∀ i (x y rleft rright : ℝ),
        0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        rleft ≤ R → rright ≤ R →
        (rleft*(t i*x*(1+(109/200 : ℝ)*(p (i+1)-y)))+
          rright*((1-t (i+1))*y*(1+(109/200 : ℝ)*(p i-x)))) ≤
            R*(773/1000 : ℝ) := by
  obtain ⟨t,ht,hload⟩ := beta773_cross_load_all_densities p hp hcap
  refine ⟨t,ht,?_⟩
  intro i x y rleft rright hx hx1 hy hy1 hrl hrr
  have hleft : 0 ≤ t i*x*(1+(109/200 : ℝ)*(p (i+1)-y)) := by
    apply mul_nonneg (mul_nonneg (ht i).1.le hx)
    exact biased_auxiliary_weight_nonnegative y (p (i+1)) (109/200)
      hy1 (hp (i+1)).1 (by norm_num) (by norm_num)
  have hright : 0 ≤ (1-t (i+1))*y*(1+(109/200 : ℝ)*(p i-x)) := by
    apply mul_nonneg (mul_nonneg (by linarith [(ht (i+1)).2]) hy)
    exact biased_auxiliary_weight_nonnegative x (p i) (109/200)
      hx1 (hp i).1 (by norm_num) (by norm_num)
  have hraw := unequal_part_load
    (t i*x*(1+(109/200 : ℝ)*(p (i+1)-y)))
    ((1-t (i+1))*y*(1+(109/200 : ℝ)*(p i-x)))
    rleft rright R (773/1000) hleft hright hrl hrr hR
    (hload i x y hx hx1 hy hy1)
  exact hraw

/-- All surviving masses above the deletion reserve are controlled by
the same choice of the five proportions. -/
theorem beta773_unequal_surviving_load
    (p : Fin 5 → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hcap : (∑ i, p i) ≤ (11/4 : ℝ))
    (R loss : ℝ) (hR : 0 ≤ R) (hloss : loss < 1) :
    ∃ t : Fin 5 → ℝ, (∀ i, 0 < t i ∧ t i < 1) ∧
      ∀ i (x y rleft rright total : ℝ),
        0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        rleft ≤ R → rright ≤ R → 1-loss ≤ total →
        (rleft*(t i*x*(1+(109/200 : ℝ)*(p (i+1)-y)))+
          rright*((1-t (i+1))*y*(1+(109/200 : ℝ)*(p i-x))))/total ≤
            (R*(773/1000 : ℝ))/(1-loss) := by
  obtain ⟨t,ht,hload⟩ := beta773_unequal_cross_load_all_densities p hp hcap R hR
  refine ⟨t,ht,?_⟩
  intro i x y rleft rright total hx hx1 hy hy1 hrl hrr htotal
  exact renormalized_load _ total (R*(773/1000)) loss
    (hload i x y rleft rright hx hx1 hy hy1 hrl hrr)
    (mul_nonneg hR (by norm_num)) htotal hloss

end Jacobson.Pentagon

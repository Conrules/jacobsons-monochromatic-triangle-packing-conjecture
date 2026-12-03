import Jacobson.EffectiveSupportFiniteAnchorRows
import Jacobson.EffectiveSupportFiniteRootReassignment
import Jacobson.EffectiveSupportGeometry
import Jacobson.PentagonLocalParameters

namespace Jacobson.FiniteModel.PentagonRoots

open EffectiveSupport
open scoped BigOperators

variable {V : Type} [Fintype V] {M : FiniteModel V}

private theorem centered_good_square_bounds (r : PentagonRoots M) :
    let T := squares (centered r.classMass)
    0 ≤ T ∧ T = squares r.classMass-(1-r.badMass)^2/5 ∧
      ∀ i, |r.classMass i-(1-r.badMass)/5| ≤ √(4/5*T) := by
  let a := r.classMass
  let z (i : Fin 5) := a i+r.badMass/5
  let mirror (i : Fin 5) := 2/5-z i
  have hz : total z = 1 := by
    unfold total z
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [show (∑ i, a i) = 1-r.badMass from r.classMass_sum]
    ring
  have hm : total mirror = 1 := by
    unfold total mirror
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change _ - total z = 1
    rw [hz]
    norm_num
  have ha : total a = 1-r.badMass := r.classMass_sum
  have hzc (i : Fin 5) : centered z i = centered a i := by
    unfold centered
    rw [hz,ha]
    unfold z
    ring
  have hmc (i : Fin 5) : centered mirror i = -centered a i := by
    unfold centered
    rw [hm,ha]
    unfold mirror z
    ring
  have hs : squares (centered z) = squares (centered a) := by simp only [squares,hzc]
  have hs' : squares (centered mirror) = squares (centered a) := by simp only [squares,hmc,neg_sq]
  have hnon : 0 ≤ squares (centered a) := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨hnon,by rw [centered_squares,ha],fun i => ?_⟩
  have hlo := each_class_lower z hz i
  have hhi := each_class_lower mirror hm i
  rw [hs] at hlo
  rw [hs'] at hhi
  dsimp only [mirror,z] at hlo hhi
  apply abs_le.2
  constructor <;> linarith only [hlo,hhi]

private theorem classMass_le_one (r : PentagonRoots M) (i : Fin 5) : r.classMass i ≤ 1 := by
  have h := Finset.single_le_sum (s := Finset.univ) (fun j _ => r.classMass_nonneg j) (Finset.mem_univ i)
  rw [r.classMass_sum] at h
  linarith only [h,r.badMass_nonneg]

/-- The numerical part of the geometric row uses the same clone classes
and the same recoloring cost in the weak and upgraded mass estimates. -/
theorem exists_local_partition_of_geometric_budget (r : PentagonRoots M)
    (hS : ∀ A : ℝ, (∀ i, r.classMass i ≤ A) → squares r.classMass ≤ 1/5+A*r.meanGoodRest)
    (hWrong : ∀ A : ℝ, (∀ i, r.classMass i ≤ A) →
      r.wrongGoodOrderedMass ≤ 1/5-squares r.classMass+3*A*r.meanGoodRest)
    (hsmall : 1200000*r.badMass+634200*r.meanGoodRest < 101) :
    ∃ label : V → Fin 5, (∀ i, |M.partMass label i-1/5| < 53/10000) ∧
      M.wrongCrossMass label < 505/10000000 := by
  let A : ℝ := 2114/10000
  let δ : ℝ := 505/10000000
  let G := (3/5)*r.badMass+(3/2)*A*r.meanGoodRest
  let T := squares (centered r.classMass)
  have hG : G < δ := by
    unfold G A δ
    linarith only [hsmall]
  obtain ⟨hT₀,hT,hEach⟩ := r.centered_good_square_bounds
  change 0 ≤ T at hT₀
  change T = squares r.classMass-(1-r.badMass)^2/5 at hT
  change ∀ i, |r.classMass i-(1-r.badMass)/5| ≤ √(4/5*T) at hEach
  have hWeak := hS 1 r.classMass_le_one
  have hTWeak : T ≤ (2*δ)/(3*A) := by
    have h₁ : (2*G)/(3*A) ≤ (2*δ)/(3*A) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hG.le (by norm_num)) (by unfold A; positivity)
    have h₂ : T ≤ (2/5)*r.badMass+r.meanGoodRest := by
      nlinarith only [hT,hWeak,sq_nonneg r.badMass]
    have h₃ : (2/5)*r.badMass+r.meanGoodRest ≤ (2*G)/(3*A) := by
      unfold G A
      norm_num
      linarith only [r.badMass_nonneg]
    exact h₂.trans (h₃.trans h₁)
  have hSq := Real.sq_sqrt (show 0 ≤ (4/5)*T by positivity)
  have hSqrt : √(4/5*T) < A-1/5 := by
    have hMul := mul_le_mul_of_nonneg_left hTWeak (by norm_num : (0:ℝ) ≤ 4/5)
    have hnum : (4/5)*(2*δ/(3*A)) < (A-1/5)^2 := by norm_num [A,δ]
    have hlt := hMul.trans_lt hnum
    by_contra! hn
    have hA : 0 ≤ A-1/5 := by norm_num [A]
    have hs := mul_self_le_mul_self hA hn
    nlinarith only [hs,hSq,hlt]
  have hClass (i : Fin 5) : r.classMass i ≤ A := by
    have hz := (abs_le.mp (hEach i)).2
    have hLo : r.classMass i ≤ √(4/5*T)+(1-r.badMass)/5 := by linarith only [hz]
    have hHi : (1-r.badMass)/5 ≤ 1/5 := by linarith only [r.badMass_nonneg]
    have hA := add_lt_add_of_lt_of_le hSqrt hHi
    exact hLo.trans (hA.le.trans_eq (by ring))
  have hStrong := hS A hClass
  have hTStrong : T ≤ (2/3)*δ := by
    have h₂ : T ≤ (2/3)*G := by
      unfold G
      nlinarith only [hT,hStrong,sq_nonneg r.badMass]
    exact h₂.trans (mul_le_mul_of_nonneg_left hG.le (by norm_num))
  have hRadius : √(4/5*T) ≤ 52/10000 := by
    have hm := mul_le_mul_of_nonneg_left hTStrong (by norm_num : (0:ℝ) ≤ 4/5)
    have hnum : (4/5)*((2/3)*δ) < (52/10000 : ℝ)^2 := by norm_num [δ]
    have hlt := hm.trans_lt hnum
    by_contra! hn
    have hns := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 52/10000) hn.le
    nlinarith only [hns,hSq,hlt]
  have hb : r.badMass ≤ (5/3)*δ := by
    have hRest := mul_nonneg (by unfold A; positivity : 0 ≤ (3/2)*A) r.meanGoodRest_nonneg
    unfold G at hG
    linarith only [hRest,hG]
  obtain ⟨label,added,hAdded,hAddedSum,hMass,hCross⟩ := r.exists_reassigned_partition
  refine ⟨label,fun i => ?_,?_⟩
  · have hAdded₁ : added i ≤ r.badMass := by
      have h := Finset.single_le_sum (s := Finset.univ) (fun j _ => hAdded j) (Finset.mem_univ i)
      rwa [hAddedSum] at h
    have hAddedB : |added i-r.badMass/5| ≤ r.badMass := by
      apply abs_le.2
      constructor <;> linarith only [hAdded i,hAdded₁,r.badMass_nonneg]
    have he : M.partMass label i-1/5 =
        (r.classMass i-(1-r.badMass)/5)+(added i-r.badMass/5) := by
      rw [hMass]
      ring
    rw [he]
    exact ((abs_add_le _ _).trans (add_le_add ((hEach i).trans hRadius) (hAddedB.trans hb))).trans_lt
      (by norm_num [δ])
  · have hActual := hWrong A hClass
    have hW : M.wrongCrossMass label ≤ G := by
      unfold G
      nlinarith only [hCross,hActual,hT,hT₀]
    exact hW.trans_lt hG

#print axioms exists_local_partition_of_geometric_budget

end Jacobson.FiniteModel.PentagonRoots

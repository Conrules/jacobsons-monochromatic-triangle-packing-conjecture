import Jacobson.PentagonCyclicDistribution
import Mathlib.Tactic

namespace Jacobson.Pentagon
open scoped BigOperators
noncomputable section

structure CyclicAllocationData (p : Fin 5 → ℝ) where
  share : Fin 5 → ℝ
  unit : ∀ i, 0 < share i ∧ share i < 1
  right : ∀ i, share i*(1+(109/200 : ℝ)*p (i+1)) ≤ (773/1000 : ℝ)
  left : ∀ i, (1-share (i+1))*(1+(109/200 : ℝ)*p i) ≤ (773/1000 : ℝ)
  both : ∀ i,
    share i*(1-(109/200 : ℝ)+(109/200 : ℝ)*p (i+1))+
    (1-share (i+1))*(1-(109/200 : ℝ)+(109/200 : ℝ)*p i) ≤ (773/1000 : ℝ)

theorem exists_cyclicAllocationData (p : Fin 5 → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hcap : (∑ i, p i) ≤ (11/4 : ℝ)) :
    Nonempty (CyclicAllocationData p) := by
  obtain ⟨t,ht⟩ := beta773_all_densities p hp hcap
  refine ⟨⟨t,fun i => ⟨(ht i).1,(ht i).2.1⟩,?_,?_,?_⟩⟩
  · intro i
    convert (ht i).2.2.1 using 1 <;> dsimp [cyclicDensityB] <;> ring
  · intro i
    convert (ht i).2.2.2.1 using 1 <;> dsimp [cyclicDensityB] <;> ring
  · intro i
    convert (ht i).2.2.2.2 using 1 <;> dsimp [cyclicDensityA] <;> ring

theorem biased_weight_point_bound {A : Type*} (degree : A → ℝ)
    (size density share β : ℝ) (hsize : 0 < size) (hshare : 0 ≤ share)
    (hdegree : ∀ a, 0 ≤ degree a) (hcorner : share*(1+(109/200 : ℝ)*density) ≤ β)
    (a : A) : cyclicAuxiliaryWeight degree size density share a ≤ β/size := by
  have hprod := mul_nonneg hshare (hdegree a)
  have hnum : share*(1+(109/200 : ℝ)*(density-degree a)) ≤ β := by
    nlinarith only [hcorner,hprod]
  have heq : cyclicAuxiliaryWeight degree size density share a =
      (share*(1+(109/200 : ℝ)*(density-degree a)))/size := by
    dsimp [cyclicAuxiliaryWeight]
    ring
  rw [heq]
  exact div_le_div_of_nonneg_right hnum hsize.le

namespace CyclicAllocationData
variable {p : Fin 5 → ℝ} (D : CyclicAllocationData p)

theorem load (i : Fin 5) (x y : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    D.share i*x*(1+(109/200 : ℝ)*(p (i+1)-y))+
      (1-D.share (i+1))*y*(1+(109/200 : ℝ)*(p i-x)) ≤ (773/1000 : ℝ) :=
  cross_load_from_corners x y (D.share i) (D.share (i+1)) (p i) (p (i+1))
    (109/200) (773/1000) hx hx1 hy hy1 (by norm_num) (D.right i) (D.left i) (D.both i)

theorem right_point {A : Type*} (degree : A → ℝ) (size : ℝ) (i : Fin 5)
    (hsize : 0 < size) (hdegree : ∀ a, 0 ≤ degree a) (a : A) :
    cyclicAuxiliaryWeight degree size (p (i+1)) (D.share i) a ≤ (773/1000 : ℝ)/size :=
  biased_weight_point_bound degree size _ _ _ hsize (D.unit i).1.le hdegree (D.right i) a

theorem left_point {A : Type*} (degree : A → ℝ) (size : ℝ) (i : Fin 5)
    (hsize : 0 < size) (hdegree : ∀ a, 0 ≤ degree a) (a : A) :
    cyclicAuxiliaryWeight degree size (p (i-1)) (1-D.share i) a ≤ (773/1000 : ℝ)/size := by
  have hi : (i-1)+1 = i := by fin_cases i <;> decide
  have hc := D.left (i-1)
  rw [hi] at hc
  exact biased_weight_point_bound degree size _ _ _ hsize
    (by linarith [(D.unit i).2]) hdegree hc a

end CyclicAllocationData
end
end Jacobson.Pentagon

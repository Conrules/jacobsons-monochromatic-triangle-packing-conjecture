import Jacobson.PentagonCyclicCycle
import Jacobson.PentagonCyclicPath0
import Jacobson.PentagonCyclicPath1
import Jacobson.PentagonCyclicPath2
import Jacobson.PentagonCyclicPath3
import Jacobson.PentagonCyclicPath4
import Jacobson.PentagonProportions
import Mathlib.Tactic

namespace Jacobson.Pentagon
open scoped BigOperators
open CyclicDensity
noncomputable section
set_option maxHeartbeats 20000000
set_option maxRecDepth 50000

def cyclicDensityA (p : Fin 5 → ℝ) (i : Fin 5) : ℝ := (91+109*p i)/200
def cyclicDensityB (p : Fin 5 → ℝ) (i : Fin 5) : ℝ := (200+109*p i)/200

private theorem sum_fin5 (f : Fin 5 → ℝ) :
    (∑ i, f i) = f 0+f 1+f 2+f 3+f 4 := by
  have hl : ([0,1,2,3,4] : List (Fin 5)).Nodup := by decide
  have hu : ([0,1,2,3,4] : List (Fin 5)).toFinset = Finset.univ := by decide
  rw [← hu, List.sum_toFinset f hl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

theorem beta773_all_densities (p : Fin 5 → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hcap : (∑ i, p i) ≤ (11/4 : ℝ)) :
    ∃ t : Fin 5 → ℝ, ∀ i,
      0 < t i ∧ t i < 1 ∧
      t i*cyclicDensityB p (i+1) ≤ (773/1000 : ℝ) ∧
      (1-t (i+1))*cyclicDensityB p i ≤ (773/1000 : ℝ) ∧
      t i*cyclicDensityA p (i+1)+(1-t (i+1))*cyclicDensityA p i ≤ (773/1000 : ℝ) := by
  let A := cyclicDensityA p
  let B := cyclicDensityB p
  let C : Fin 5 → ℝ := fun i => (773/1000)/(A i*A (i+1))-1/A (i+1)
  let L : Fin 5 → ℝ := fun i => 1/A i-(773/1000)/(A i*B (i-1))
  have hsum : p 0+p 1+p 2+p 3+p 4 ≤ (11/4 : ℝ) := by
    rwa [sum_fin5] at hcap

  have ha0 : 0 < 91+109*p 0 := by linarith [(hp 0).1]
  have hb0 : 0 < 200+109*p 0 := by linarith [(hp 0).1]
  have ha1 : 0 < 91+109*p 1 := by linarith [(hp 1).1]
  have hb1 : 0 < 200+109*p 1 := by linarith [(hp 1).1]
  have ha2 : 0 < 91+109*p 2 := by linarith [(hp 2).1]
  have hb2 : 0 < 200+109*p 2 := by linarith [(hp 2).1]
  have ha3 : 0 < 91+109*p 3 := by linarith [(hp 3).1]
  have hb3 : 0 < 200+109*p 3 := by linarith [(hp 3).1]
  have ha4 : 0 < 91+109*p 4 := by linarith [(hp 4).1]
  have hb4 : 0 < 200+109*p 4 := by linarith [(hp 4).1]
  have hcycle : 0 ≤ ∑ i, C i := by
    have hpoly := cycle_nonnegative (p 0) (p 1) (p 2) (p 3) (p 4) (hp 0) (hp 1) (hp 2) (hp 3) (hp 4) hsum
    have hid : (∑ i, C i) = 40*numerator_cycle (p 0) (p 1) (p 2) (p 3) (p 4)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)) := by
      rw [sum_fin5]
      change ((773/1000)/(((91+109*p 0)/200)*((91+109*p 1)/200))-1/((91+109*p 1)/200)) + ((773/1000)/(((91+109*p 1)/200)*((91+109*p 2)/200))-1/((91+109*p 2)/200)) + ((773/1000)/(((91+109*p 2)/200)*((91+109*p 3)/200))-1/((91+109*p 3)/200)) + ((773/1000)/(((91+109*p 3)/200)*((91+109*p 4)/200))-1/((91+109*p 4)/200)) + ((773/1000)/(((91+109*p 4)/200)*((91+109*p 0)/200))-1/((91+109*p 0)/200)) = 40*numerator_cycle (p 0) (p 1) (p 2) (p 3) (p 4)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4))
      unfold numerator_cycle
      field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
      <;> ring
    rw [hid]
    positivity
  have hpaths : ∀ i : Fin 5, ∀ n : Fin 5, pathValue L C i n.val ≤ (773/1000)/(A i*B (i+1)) := by
    intro i n
    fin_cases i <;> fin_cases n
    · have hpoly := path0_nonnegative (p 0) (p 1) (p 2) (p 3) (p 4) (hp 0) (hp 1) (hp 2) (hp 3) (hp 4) (by linarith only [hsum])
      have hid : (773/1000)/(A 0*B (0+1))-pathValue L C 0 0 =
          40*numerator_path0 (p 0) (p 1) (p 2) (p 3) (p 4)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 4)*(200+109*p 1)) := by
        change (773/1000)/(((91+109*p 0)/200)*((200+109*p 1)/200))-(1/((91+109*p 0)/200)-(773/1000)/(((91+109*p 0)/200)*((200+109*p 4)/200))) = 40*numerator_path0 (p 0) (p 1) (p 2) (p 3) (p 4)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 4)*(200+109*p 1))
        unfold numerator_path0
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path0 (p 0) (p 1) (p 2) (p 3) (p 4)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 4)*(200+109*p 1)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path1_nonnegative (p 4) (p 0) (p 1) (p 2) (p 3) (hp 4) (hp 0) (hp 1) (hp 2) (hp 3) (by linarith only [hsum])
      have hid : (773/1000)/(A 0*B (0+1))-pathValue L C 0 1 =
          40*numerator_path1 (p 4) (p 0) (p 1) (p 2) (p 3)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 3)*(200+109*p 1)) := by
        change (773/1000)/(((91+109*p 0)/200)*((200+109*p 1)/200))-((1/((91+109*p 4)/200)-(773/1000)/(((91+109*p 4)/200)*((200+109*p 3)/200)))-((773/1000)/(((91+109*p 4)/200)*((91+109*p 0)/200))-1/((91+109*p 0)/200))) = 40*numerator_path1 (p 4) (p 0) (p 1) (p 2) (p 3)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 3)*(200+109*p 1))
        unfold numerator_path1
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path1 (p 4) (p 0) (p 1) (p 2) (p 3)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 3)*(200+109*p 1)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path2_nonnegative (p 3) (p 4) (p 0) (p 1) (p 2) (hp 3) (hp 4) (hp 0) (hp 1) (hp 2) (by linarith only [hsum])
      have hid : (773/1000)/(A 0*B (0+1))-pathValue L C 0 2 =
          40*numerator_path2 (p 3) (p 4) (p 0) (p 1) (p 2)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 2)*(200+109*p 1)) := by
        change (773/1000)/(((91+109*p 0)/200)*((200+109*p 1)/200))-(((1/((91+109*p 3)/200)-(773/1000)/(((91+109*p 3)/200)*((200+109*p 2)/200)))-((773/1000)/(((91+109*p 3)/200)*((91+109*p 4)/200))-1/((91+109*p 4)/200)))-((773/1000)/(((91+109*p 4)/200)*((91+109*p 0)/200))-1/((91+109*p 0)/200))) = 40*numerator_path2 (p 3) (p 4) (p 0) (p 1) (p 2)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 2)*(200+109*p 1))
        unfold numerator_path2
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path2 (p 3) (p 4) (p 0) (p 1) (p 2)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 2)*(200+109*p 1)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path3_nonnegative (p 2) (p 3) (p 4) (p 0) (p 1) (hp 2) (hp 3) (hp 4) (hp 0) (hp 1) (by linarith only [hsum])
      have hid : (773/1000)/(A 0*B (0+1))-pathValue L C 0 3 =
          40*numerator_path3 (p 2) (p 3) (p 4) (p 0) (p 1)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 1)*(200+109*p 1)) := by
        change (773/1000)/(((91+109*p 0)/200)*((200+109*p 1)/200))-((((1/((91+109*p 2)/200)-(773/1000)/(((91+109*p 2)/200)*((200+109*p 1)/200)))-((773/1000)/(((91+109*p 2)/200)*((91+109*p 3)/200))-1/((91+109*p 3)/200)))-((773/1000)/(((91+109*p 3)/200)*((91+109*p 4)/200))-1/((91+109*p 4)/200)))-((773/1000)/(((91+109*p 4)/200)*((91+109*p 0)/200))-1/((91+109*p 0)/200))) = 40*numerator_path3 (p 2) (p 3) (p 4) (p 0) (p 1)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 1)*(200+109*p 1))
        unfold numerator_path3
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path3 (p 2) (p 3) (p 4) (p 0) (p 1)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 1)*(200+109*p 1)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path4_nonnegative (p 1) (p 2) (p 3) (p 4) (p 0) (hp 1) (hp 2) (hp 3) (hp 4) (hp 0) (by linarith only [hsum])
      have hid : (773/1000)/(A 0*B (0+1))-pathValue L C 0 4 =
          40*numerator_path4 (p 1) (p 2) (p 3) (p 4) (p 0)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 0)*(200+109*p 1)) := by
        change (773/1000)/(((91+109*p 0)/200)*((200+109*p 1)/200))-(((((1/((91+109*p 1)/200)-(773/1000)/(((91+109*p 1)/200)*((200+109*p 0)/200)))-((773/1000)/(((91+109*p 1)/200)*((91+109*p 2)/200))-1/((91+109*p 2)/200)))-((773/1000)/(((91+109*p 2)/200)*((91+109*p 3)/200))-1/((91+109*p 3)/200)))-((773/1000)/(((91+109*p 3)/200)*((91+109*p 4)/200))-1/((91+109*p 4)/200)))-((773/1000)/(((91+109*p 4)/200)*((91+109*p 0)/200))-1/((91+109*p 0)/200))) = 40*numerator_path4 (p 1) (p 2) (p 3) (p 4) (p 0)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 0)*(200+109*p 1))
        unfold numerator_path4
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path4 (p 1) (p 2) (p 3) (p 4) (p 0)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 0)*(200+109*p 1)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path0_nonnegative (p 1) (p 2) (p 3) (p 4) (p 0) (hp 1) (hp 2) (hp 3) (hp 4) (hp 0) (by linarith only [hsum])
      have hid : (773/1000)/(A 1*B (1+1))-pathValue L C 1 0 =
          40*numerator_path0 (p 1) (p 2) (p 3) (p 4) (p 0)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 0)*(200+109*p 2)) := by
        change (773/1000)/(((91+109*p 1)/200)*((200+109*p 2)/200))-(1/((91+109*p 1)/200)-(773/1000)/(((91+109*p 1)/200)*((200+109*p 0)/200))) = 40*numerator_path0 (p 1) (p 2) (p 3) (p 4) (p 0)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 0)*(200+109*p 2))
        unfold numerator_path0
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path0 (p 1) (p 2) (p 3) (p 4) (p 0)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 0)*(200+109*p 2)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path1_nonnegative (p 0) (p 1) (p 2) (p 3) (p 4) (hp 0) (hp 1) (hp 2) (hp 3) (hp 4) (by linarith only [hsum])
      have hid : (773/1000)/(A 1*B (1+1))-pathValue L C 1 1 =
          40*numerator_path1 (p 0) (p 1) (p 2) (p 3) (p 4)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 4)*(200+109*p 2)) := by
        change (773/1000)/(((91+109*p 1)/200)*((200+109*p 2)/200))-((1/((91+109*p 0)/200)-(773/1000)/(((91+109*p 0)/200)*((200+109*p 4)/200)))-((773/1000)/(((91+109*p 0)/200)*((91+109*p 1)/200))-1/((91+109*p 1)/200))) = 40*numerator_path1 (p 0) (p 1) (p 2) (p 3) (p 4)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 4)*(200+109*p 2))
        unfold numerator_path1
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path1 (p 0) (p 1) (p 2) (p 3) (p 4)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 4)*(200+109*p 2)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path2_nonnegative (p 4) (p 0) (p 1) (p 2) (p 3) (hp 4) (hp 0) (hp 1) (hp 2) (hp 3) (by linarith only [hsum])
      have hid : (773/1000)/(A 1*B (1+1))-pathValue L C 1 2 =
          40*numerator_path2 (p 4) (p 0) (p 1) (p 2) (p 3)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 3)*(200+109*p 2)) := by
        change (773/1000)/(((91+109*p 1)/200)*((200+109*p 2)/200))-(((1/((91+109*p 4)/200)-(773/1000)/(((91+109*p 4)/200)*((200+109*p 3)/200)))-((773/1000)/(((91+109*p 4)/200)*((91+109*p 0)/200))-1/((91+109*p 0)/200)))-((773/1000)/(((91+109*p 0)/200)*((91+109*p 1)/200))-1/((91+109*p 1)/200))) = 40*numerator_path2 (p 4) (p 0) (p 1) (p 2) (p 3)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 3)*(200+109*p 2))
        unfold numerator_path2
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path2 (p 4) (p 0) (p 1) (p 2) (p 3)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 3)*(200+109*p 2)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path3_nonnegative (p 3) (p 4) (p 0) (p 1) (p 2) (hp 3) (hp 4) (hp 0) (hp 1) (hp 2) (by linarith only [hsum])
      have hid : (773/1000)/(A 1*B (1+1))-pathValue L C 1 3 =
          40*numerator_path3 (p 3) (p 4) (p 0) (p 1) (p 2)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 2)*(200+109*p 2)) := by
        change (773/1000)/(((91+109*p 1)/200)*((200+109*p 2)/200))-((((1/((91+109*p 3)/200)-(773/1000)/(((91+109*p 3)/200)*((200+109*p 2)/200)))-((773/1000)/(((91+109*p 3)/200)*((91+109*p 4)/200))-1/((91+109*p 4)/200)))-((773/1000)/(((91+109*p 4)/200)*((91+109*p 0)/200))-1/((91+109*p 0)/200)))-((773/1000)/(((91+109*p 0)/200)*((91+109*p 1)/200))-1/((91+109*p 1)/200))) = 40*numerator_path3 (p 3) (p 4) (p 0) (p 1) (p 2)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 2)*(200+109*p 2))
        unfold numerator_path3
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path3 (p 3) (p 4) (p 0) (p 1) (p 2)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 2)*(200+109*p 2)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path4_nonnegative (p 2) (p 3) (p 4) (p 0) (p 1) (hp 2) (hp 3) (hp 4) (hp 0) (hp 1) (by linarith only [hsum])
      have hid : (773/1000)/(A 1*B (1+1))-pathValue L C 1 4 =
          40*numerator_path4 (p 2) (p 3) (p 4) (p 0) (p 1)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 1)*(200+109*p 2)) := by
        change (773/1000)/(((91+109*p 1)/200)*((200+109*p 2)/200))-(((((1/((91+109*p 2)/200)-(773/1000)/(((91+109*p 2)/200)*((200+109*p 1)/200)))-((773/1000)/(((91+109*p 2)/200)*((91+109*p 3)/200))-1/((91+109*p 3)/200)))-((773/1000)/(((91+109*p 3)/200)*((91+109*p 4)/200))-1/((91+109*p 4)/200)))-((773/1000)/(((91+109*p 4)/200)*((91+109*p 0)/200))-1/((91+109*p 0)/200)))-((773/1000)/(((91+109*p 0)/200)*((91+109*p 1)/200))-1/((91+109*p 1)/200))) = 40*numerator_path4 (p 2) (p 3) (p 4) (p 0) (p 1)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 1)*(200+109*p 2))
        unfold numerator_path4
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path4 (p 2) (p 3) (p 4) (p 0) (p 1)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 1)*(200+109*p 2)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path0_nonnegative (p 2) (p 3) (p 4) (p 0) (p 1) (hp 2) (hp 3) (hp 4) (hp 0) (hp 1) (by linarith only [hsum])
      have hid : (773/1000)/(A 2*B (2+1))-pathValue L C 2 0 =
          40*numerator_path0 (p 2) (p 3) (p 4) (p 0) (p 1)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 1)*(200+109*p 3)) := by
        change (773/1000)/(((91+109*p 2)/200)*((200+109*p 3)/200))-(1/((91+109*p 2)/200)-(773/1000)/(((91+109*p 2)/200)*((200+109*p 1)/200))) = 40*numerator_path0 (p 2) (p 3) (p 4) (p 0) (p 1)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 1)*(200+109*p 3))
        unfold numerator_path0
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path0 (p 2) (p 3) (p 4) (p 0) (p 1)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 1)*(200+109*p 3)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path1_nonnegative (p 1) (p 2) (p 3) (p 4) (p 0) (hp 1) (hp 2) (hp 3) (hp 4) (hp 0) (by linarith only [hsum])
      have hid : (773/1000)/(A 2*B (2+1))-pathValue L C 2 1 =
          40*numerator_path1 (p 1) (p 2) (p 3) (p 4) (p 0)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 0)*(200+109*p 3)) := by
        change (773/1000)/(((91+109*p 2)/200)*((200+109*p 3)/200))-((1/((91+109*p 1)/200)-(773/1000)/(((91+109*p 1)/200)*((200+109*p 0)/200)))-((773/1000)/(((91+109*p 1)/200)*((91+109*p 2)/200))-1/((91+109*p 2)/200))) = 40*numerator_path1 (p 1) (p 2) (p 3) (p 4) (p 0)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 0)*(200+109*p 3))
        unfold numerator_path1
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path1 (p 1) (p 2) (p 3) (p 4) (p 0)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 0)*(200+109*p 3)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path2_nonnegative (p 0) (p 1) (p 2) (p 3) (p 4) (hp 0) (hp 1) (hp 2) (hp 3) (hp 4) (by linarith only [hsum])
      have hid : (773/1000)/(A 2*B (2+1))-pathValue L C 2 2 =
          40*numerator_path2 (p 0) (p 1) (p 2) (p 3) (p 4)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 4)*(200+109*p 3)) := by
        change (773/1000)/(((91+109*p 2)/200)*((200+109*p 3)/200))-(((1/((91+109*p 0)/200)-(773/1000)/(((91+109*p 0)/200)*((200+109*p 4)/200)))-((773/1000)/(((91+109*p 0)/200)*((91+109*p 1)/200))-1/((91+109*p 1)/200)))-((773/1000)/(((91+109*p 1)/200)*((91+109*p 2)/200))-1/((91+109*p 2)/200))) = 40*numerator_path2 (p 0) (p 1) (p 2) (p 3) (p 4)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 4)*(200+109*p 3))
        unfold numerator_path2
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path2 (p 0) (p 1) (p 2) (p 3) (p 4)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 4)*(200+109*p 3)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path3_nonnegative (p 4) (p 0) (p 1) (p 2) (p 3) (hp 4) (hp 0) (hp 1) (hp 2) (hp 3) (by linarith only [hsum])
      have hid : (773/1000)/(A 2*B (2+1))-pathValue L C 2 3 =
          40*numerator_path3 (p 4) (p 0) (p 1) (p 2) (p 3)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 3)*(200+109*p 3)) := by
        change (773/1000)/(((91+109*p 2)/200)*((200+109*p 3)/200))-((((1/((91+109*p 4)/200)-(773/1000)/(((91+109*p 4)/200)*((200+109*p 3)/200)))-((773/1000)/(((91+109*p 4)/200)*((91+109*p 0)/200))-1/((91+109*p 0)/200)))-((773/1000)/(((91+109*p 0)/200)*((91+109*p 1)/200))-1/((91+109*p 1)/200)))-((773/1000)/(((91+109*p 1)/200)*((91+109*p 2)/200))-1/((91+109*p 2)/200))) = 40*numerator_path3 (p 4) (p 0) (p 1) (p 2) (p 3)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 3)*(200+109*p 3))
        unfold numerator_path3
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path3 (p 4) (p 0) (p 1) (p 2) (p 3)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 3)*(200+109*p 3)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path4_nonnegative (p 3) (p 4) (p 0) (p 1) (p 2) (hp 3) (hp 4) (hp 0) (hp 1) (hp 2) (by linarith only [hsum])
      have hid : (773/1000)/(A 2*B (2+1))-pathValue L C 2 4 =
          40*numerator_path4 (p 3) (p 4) (p 0) (p 1) (p 2)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 2)*(200+109*p 3)) := by
        change (773/1000)/(((91+109*p 2)/200)*((200+109*p 3)/200))-(((((1/((91+109*p 3)/200)-(773/1000)/(((91+109*p 3)/200)*((200+109*p 2)/200)))-((773/1000)/(((91+109*p 3)/200)*((91+109*p 4)/200))-1/((91+109*p 4)/200)))-((773/1000)/(((91+109*p 4)/200)*((91+109*p 0)/200))-1/((91+109*p 0)/200)))-((773/1000)/(((91+109*p 0)/200)*((91+109*p 1)/200))-1/((91+109*p 1)/200)))-((773/1000)/(((91+109*p 1)/200)*((91+109*p 2)/200))-1/((91+109*p 2)/200))) = 40*numerator_path4 (p 3) (p 4) (p 0) (p 1) (p 2)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 2)*(200+109*p 3))
        unfold numerator_path4
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path4 (p 3) (p 4) (p 0) (p 1) (p 2)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 2)*(200+109*p 3)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path0_nonnegative (p 3) (p 4) (p 0) (p 1) (p 2) (hp 3) (hp 4) (hp 0) (hp 1) (hp 2) (by linarith only [hsum])
      have hid : (773/1000)/(A 3*B (3+1))-pathValue L C 3 0 =
          40*numerator_path0 (p 3) (p 4) (p 0) (p 1) (p 2)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 2)*(200+109*p 4)) := by
        change (773/1000)/(((91+109*p 3)/200)*((200+109*p 4)/200))-(1/((91+109*p 3)/200)-(773/1000)/(((91+109*p 3)/200)*((200+109*p 2)/200))) = 40*numerator_path0 (p 3) (p 4) (p 0) (p 1) (p 2)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 2)*(200+109*p 4))
        unfold numerator_path0
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path0 (p 3) (p 4) (p 0) (p 1) (p 2)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 2)*(200+109*p 4)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path1_nonnegative (p 2) (p 3) (p 4) (p 0) (p 1) (hp 2) (hp 3) (hp 4) (hp 0) (hp 1) (by linarith only [hsum])
      have hid : (773/1000)/(A 3*B (3+1))-pathValue L C 3 1 =
          40*numerator_path1 (p 2) (p 3) (p 4) (p 0) (p 1)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 1)*(200+109*p 4)) := by
        change (773/1000)/(((91+109*p 3)/200)*((200+109*p 4)/200))-((1/((91+109*p 2)/200)-(773/1000)/(((91+109*p 2)/200)*((200+109*p 1)/200)))-((773/1000)/(((91+109*p 2)/200)*((91+109*p 3)/200))-1/((91+109*p 3)/200))) = 40*numerator_path1 (p 2) (p 3) (p 4) (p 0) (p 1)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 1)*(200+109*p 4))
        unfold numerator_path1
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path1 (p 2) (p 3) (p 4) (p 0) (p 1)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 1)*(200+109*p 4)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path2_nonnegative (p 1) (p 2) (p 3) (p 4) (p 0) (hp 1) (hp 2) (hp 3) (hp 4) (hp 0) (by linarith only [hsum])
      have hid : (773/1000)/(A 3*B (3+1))-pathValue L C 3 2 =
          40*numerator_path2 (p 1) (p 2) (p 3) (p 4) (p 0)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 0)*(200+109*p 4)) := by
        change (773/1000)/(((91+109*p 3)/200)*((200+109*p 4)/200))-(((1/((91+109*p 1)/200)-(773/1000)/(((91+109*p 1)/200)*((200+109*p 0)/200)))-((773/1000)/(((91+109*p 1)/200)*((91+109*p 2)/200))-1/((91+109*p 2)/200)))-((773/1000)/(((91+109*p 2)/200)*((91+109*p 3)/200))-1/((91+109*p 3)/200))) = 40*numerator_path2 (p 1) (p 2) (p 3) (p 4) (p 0)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 0)*(200+109*p 4))
        unfold numerator_path2
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path2 (p 1) (p 2) (p 3) (p 4) (p 0)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 0)*(200+109*p 4)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path3_nonnegative (p 0) (p 1) (p 2) (p 3) (p 4) (hp 0) (hp 1) (hp 2) (hp 3) (hp 4) (by linarith only [hsum])
      have hid : (773/1000)/(A 3*B (3+1))-pathValue L C 3 3 =
          40*numerator_path3 (p 0) (p 1) (p 2) (p 3) (p 4)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 4)*(200+109*p 4)) := by
        change (773/1000)/(((91+109*p 3)/200)*((200+109*p 4)/200))-((((1/((91+109*p 0)/200)-(773/1000)/(((91+109*p 0)/200)*((200+109*p 4)/200)))-((773/1000)/(((91+109*p 0)/200)*((91+109*p 1)/200))-1/((91+109*p 1)/200)))-((773/1000)/(((91+109*p 1)/200)*((91+109*p 2)/200))-1/((91+109*p 2)/200)))-((773/1000)/(((91+109*p 2)/200)*((91+109*p 3)/200))-1/((91+109*p 3)/200))) = 40*numerator_path3 (p 0) (p 1) (p 2) (p 3) (p 4)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 4)*(200+109*p 4))
        unfold numerator_path3
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path3 (p 0) (p 1) (p 2) (p 3) (p 4)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 4)*(200+109*p 4)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path4_nonnegative (p 4) (p 0) (p 1) (p 2) (p 3) (hp 4) (hp 0) (hp 1) (hp 2) (hp 3) (by linarith only [hsum])
      have hid : (773/1000)/(A 3*B (3+1))-pathValue L C 3 4 =
          40*numerator_path4 (p 4) (p 0) (p 1) (p 2) (p 3)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 3)*(200+109*p 4)) := by
        change (773/1000)/(((91+109*p 3)/200)*((200+109*p 4)/200))-(((((1/((91+109*p 4)/200)-(773/1000)/(((91+109*p 4)/200)*((200+109*p 3)/200)))-((773/1000)/(((91+109*p 4)/200)*((91+109*p 0)/200))-1/((91+109*p 0)/200)))-((773/1000)/(((91+109*p 0)/200)*((91+109*p 1)/200))-1/((91+109*p 1)/200)))-((773/1000)/(((91+109*p 1)/200)*((91+109*p 2)/200))-1/((91+109*p 2)/200)))-((773/1000)/(((91+109*p 2)/200)*((91+109*p 3)/200))-1/((91+109*p 3)/200))) = 40*numerator_path4 (p 4) (p 0) (p 1) (p 2) (p 3)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 3)*(200+109*p 4))
        unfold numerator_path4
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path4 (p 4) (p 0) (p 1) (p 2) (p 3)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 3)*(200+109*p 4)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path0_nonnegative (p 4) (p 0) (p 1) (p 2) (p 3) (hp 4) (hp 0) (hp 1) (hp 2) (hp 3) (by linarith only [hsum])
      have hid : (773/1000)/(A 4*B (4+1))-pathValue L C 4 0 =
          40*numerator_path0 (p 4) (p 0) (p 1) (p 2) (p 3)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 3)*(200+109*p 0)) := by
        change (773/1000)/(((91+109*p 4)/200)*((200+109*p 0)/200))-(1/((91+109*p 4)/200)-(773/1000)/(((91+109*p 4)/200)*((200+109*p 3)/200))) = 40*numerator_path0 (p 4) (p 0) (p 1) (p 2) (p 3)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 3)*(200+109*p 0))
        unfold numerator_path0
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path0 (p 4) (p 0) (p 1) (p 2) (p 3)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 3)*(200+109*p 0)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path1_nonnegative (p 3) (p 4) (p 0) (p 1) (p 2) (hp 3) (hp 4) (hp 0) (hp 1) (hp 2) (by linarith only [hsum])
      have hid : (773/1000)/(A 4*B (4+1))-pathValue L C 4 1 =
          40*numerator_path1 (p 3) (p 4) (p 0) (p 1) (p 2)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 2)*(200+109*p 0)) := by
        change (773/1000)/(((91+109*p 4)/200)*((200+109*p 0)/200))-((1/((91+109*p 3)/200)-(773/1000)/(((91+109*p 3)/200)*((200+109*p 2)/200)))-((773/1000)/(((91+109*p 3)/200)*((91+109*p 4)/200))-1/((91+109*p 4)/200))) = 40*numerator_path1 (p 3) (p 4) (p 0) (p 1) (p 2)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 2)*(200+109*p 0))
        unfold numerator_path1
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path1 (p 3) (p 4) (p 0) (p 1) (p 2)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 2)*(200+109*p 0)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path2_nonnegative (p 2) (p 3) (p 4) (p 0) (p 1) (hp 2) (hp 3) (hp 4) (hp 0) (hp 1) (by linarith only [hsum])
      have hid : (773/1000)/(A 4*B (4+1))-pathValue L C 4 2 =
          40*numerator_path2 (p 2) (p 3) (p 4) (p 0) (p 1)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 1)*(200+109*p 0)) := by
        change (773/1000)/(((91+109*p 4)/200)*((200+109*p 0)/200))-(((1/((91+109*p 2)/200)-(773/1000)/(((91+109*p 2)/200)*((200+109*p 1)/200)))-((773/1000)/(((91+109*p 2)/200)*((91+109*p 3)/200))-1/((91+109*p 3)/200)))-((773/1000)/(((91+109*p 3)/200)*((91+109*p 4)/200))-1/((91+109*p 4)/200))) = 40*numerator_path2 (p 2) (p 3) (p 4) (p 0) (p 1)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 1)*(200+109*p 0))
        unfold numerator_path2
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path2 (p 2) (p 3) (p 4) (p 0) (p 1)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 1)*(200+109*p 0)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path3_nonnegative (p 1) (p 2) (p 3) (p 4) (p 0) (hp 1) (hp 2) (hp 3) (hp 4) (hp 0) (by linarith only [hsum])
      have hid : (773/1000)/(A 4*B (4+1))-pathValue L C 4 3 =
          40*numerator_path3 (p 1) (p 2) (p 3) (p 4) (p 0)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 0)*(200+109*p 0)) := by
        change (773/1000)/(((91+109*p 4)/200)*((200+109*p 0)/200))-((((1/((91+109*p 1)/200)-(773/1000)/(((91+109*p 1)/200)*((200+109*p 0)/200)))-((773/1000)/(((91+109*p 1)/200)*((91+109*p 2)/200))-1/((91+109*p 2)/200)))-((773/1000)/(((91+109*p 2)/200)*((91+109*p 3)/200))-1/((91+109*p 3)/200)))-((773/1000)/(((91+109*p 3)/200)*((91+109*p 4)/200))-1/((91+109*p 4)/200))) = 40*numerator_path3 (p 1) (p 2) (p 3) (p 4) (p 0)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 0)*(200+109*p 0))
        unfold numerator_path3
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path3 (p 1) (p 2) (p 3) (p 4) (p 0)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 0)*(200+109*p 0)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    · have hpoly := path4_nonnegative (p 0) (p 1) (p 2) (p 3) (p 4) (hp 0) (hp 1) (hp 2) (hp 3) (hp 4) (by linarith only [hsum])
      have hid : (773/1000)/(A 4*B (4+1))-pathValue L C 4 4 =
          40*numerator_path4 (p 0) (p 1) (p 2) (p 3) (p 4)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 4)*(200+109*p 0)) := by
        change (773/1000)/(((91+109*p 4)/200)*((200+109*p 0)/200))-(((((1/((91+109*p 0)/200)-(773/1000)/(((91+109*p 0)/200)*((200+109*p 4)/200)))-((773/1000)/(((91+109*p 0)/200)*((91+109*p 1)/200))-1/((91+109*p 1)/200)))-((773/1000)/(((91+109*p 1)/200)*((91+109*p 2)/200))-1/((91+109*p 2)/200)))-((773/1000)/(((91+109*p 2)/200)*((91+109*p 3)/200))-1/((91+109*p 3)/200)))-((773/1000)/(((91+109*p 3)/200)*((91+109*p 4)/200))-1/((91+109*p 4)/200))) = 40*numerator_path4 (p 0) (p 1) (p 2) (p 3) (p 4)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 4)*(200+109*p 0))
        unfold numerator_path4
        field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4, ne_of_gt hb0, ne_of_gt hb1, ne_of_gt hb2, ne_of_gt hb3, ne_of_gt hb4]
        <;> ring
      have hnonneg : 0 ≤ 40*numerator_path4 (p 0) (p 1) (p 2) (p 3) (p 4)/((91+109*p 0)*(91+109*p 1)*(91+109*p 2)*(91+109*p 3)*(91+109*p 4)*(200+109*p 4)*(200+109*p 0)) := by positivity
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
  exact cyclic_proportions_from_paths A B (773/1000)
    (fun i => by dsimp [A,cyclicDensityA]; have h := (hp i).1; positivity)
    (fun i => by dsimp [B,cyclicDensityB]; linarith [(hp i).1])
    (by norm_num) hcycle hpaths

end
end Jacobson.Pentagon


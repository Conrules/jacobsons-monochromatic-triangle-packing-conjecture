import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace Jacobson.Pentagon.CyclicDensity
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
set_option linter.unusedVariables false
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "def numerator_cycle"
def numerator_cycle (p0 p1 p2 p3 p4 : ℝ) : ℝ := 773*((91+109*p2)*(91+109*p3)*(91+109*p4) + (91+109*p0)*(91+109*p3)*(91+109*p4) + (91+109*p0)*(91+109*p1)*(91+109*p4) + (91+109*p0)*(91+109*p1)*(91+109*p2) + (91+109*p1)*(91+109*p2)*(91+109*p3)) - 5*((91+109*p1)*(91+109*p2)*(91+109*p3)*(91+109*p4) + (91+109*p0)*(91+109*p2)*(91+109*p3)*(91+109*p4) + (91+109*p0)*(91+109*p1)*(91+109*p3)*(91+109*p4) + (91+109*p0)*(91+109*p1)*(91+109*p2)*(91+109*p4) + (91+109*p0)*(91+109*p1)*(91+109*p2)*(91+109*p3))
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem affine_between"
private theorem affine_between (f : ℝ → ℝ)
    (hf : ∀ x, f x = (1-x)*f 0+x*f 1) (l u x : ℝ)
    (hl : l ≤ x) (hu : x ≤ u) (hfl : 0 ≤ f l) (hfu : 0 ≤ f u) : 0 ≤ f x := by
  rw [hf l] at hfl
  rw [hf u] at hfu
  rw [hf x]
  by_cases hs : f 0 ≤ f 1
  · have h := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hs)
    nlinarith only [h,hfl]
  · have h := mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ f 0-f 1)
    nlinarith only [h,hfu]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private def residual"
private def residual (lam p0 p1 p2 p3 p4 : ℝ) : ℝ :=
  numerator_cycle p0 p1 p2 p3 p4-lam*(11-4*(p0+p1+p2+p3+p4))

#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem residual_affine0"
private theorem residual_affine0 (lam p0 p1 p2 p3 p4 : ℝ) :
    residual lam p0 p1 p2 p3 p4 = (1-p0)*residual lam 0 p1 p2 p3 p4+p0*residual lam 1 p1 p2 p3 p4 := by
  dsimp [residual,numerator_cycle]
  ring
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem residual_affine1"
private theorem residual_affine1 (lam p0 p1 p2 p3 p4 : ℝ) :
    residual lam p0 p1 p2 p3 p4 = (1-p1)*residual lam p0 0 p2 p3 p4+p1*residual lam p0 1 p2 p3 p4 := by
  dsimp [residual,numerator_cycle]
  ring
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem residual_affine2"
private theorem residual_affine2 (lam p0 p1 p2 p3 p4 : ℝ) :
    residual lam p0 p1 p2 p3 p4 = (1-p2)*residual lam p0 p1 0 p3 p4+p2*residual lam p0 p1 1 p3 p4 := by
  dsimp [residual,numerator_cycle]
  ring
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem residual_affine3"
private theorem residual_affine3 (lam p0 p1 p2 p3 p4 : ℝ) :
    residual lam p0 p1 p2 p3 p4 = (1-p3)*residual lam p0 p1 p2 0 p4+p3*residual lam p0 p1 p2 1 p4 := by
  dsimp [residual,numerator_cycle]
  ring
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem residual_affine4"
private theorem residual_affine4 (lam p0 p1 p2 p3 p4 : ℝ) :
    residual lam p0 p1 p2 p3 p4 = (1-p4)*residual lam p0 p1 p2 p3 0+p4*residual lam p0 p1 p2 p3 1 := by
  dsimp [residual,numerator_cycle]
  ring
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem residual_box"
private theorem residual_box (lam p0 p1 p2 p3 p4 l0 l1 l2 l3 l4 u0 u1 u2 u3 u4 : ℝ)
    (hl0 : l0 ≤ p0) (hu0 : p0 ≤ u0) (hl1 : l1 ≤ p1) (hu1 : p1 ≤ u1) (hl2 : l2 ≤ p2) (hu2 : p2 ≤ u2) (hl3 : l3 ≤ p3) (hu3 : p3 ≤ u3) (hl4 : l4 ≤ p4) (hu4 : p4 ≤ u4)
    (hv : ∀ b0 b1 b2 b3 b4 : Bool, 0 ≤ residual lam
      (if b0 then u0 else l0) (if b1 then u1 else l1) (if b2 then u2 else l2) (if b3 then u3 else l3) (if b4 then u4 else l4)) :
    0 ≤ residual lam p0 p1 p2 p3 p4 := by
  apply affine_between (fun x => residual lam x p1 p2 p3 p4)
    (fun x => residual_affine0 lam x p1 p2 p3 p4) l0 u0 p0 hl0 hu0
  ·
    apply affine_between (fun x => residual lam l0 x p2 p3 p4)
      (fun x => residual_affine1 lam l0 x p2 p3 p4) l1 u1 p1 hl1 hu1
    ·
      apply affine_between (fun x => residual lam l0 l1 x p3 p4)
        (fun x => residual_affine2 lam l0 l1 x p3 p4) l2 u2 p2 hl2 hu2
      ·
        apply affine_between (fun x => residual lam l0 l1 l2 x p4)
          (fun x => residual_affine3 lam l0 l1 l2 x p4) l3 u3 p3 hl3 hu3
        ·
          apply affine_between (fun x => residual lam l0 l1 l2 l3 x)
            (fun x => residual_affine4 lam l0 l1 l2 l3 x) l4 u4 p4 hl4 hu4
          ·
            exact hv false false false false false
          ·
            exact hv false false false false true
        ·
          apply affine_between (fun x => residual lam l0 l1 l2 u3 x)
            (fun x => residual_affine4 lam l0 l1 l2 u3 x) l4 u4 p4 hl4 hu4
          ·
            exact hv false false false true false
          ·
            exact hv false false false true true
      ·
        apply affine_between (fun x => residual lam l0 l1 u2 x p4)
          (fun x => residual_affine3 lam l0 l1 u2 x p4) l3 u3 p3 hl3 hu3
        ·
          apply affine_between (fun x => residual lam l0 l1 u2 l3 x)
            (fun x => residual_affine4 lam l0 l1 u2 l3 x) l4 u4 p4 hl4 hu4
          ·
            exact hv false false true false false
          ·
            exact hv false false true false true
        ·
          apply affine_between (fun x => residual lam l0 l1 u2 u3 x)
            (fun x => residual_affine4 lam l0 l1 u2 u3 x) l4 u4 p4 hl4 hu4
          ·
            exact hv false false true true false
          ·
            exact hv false false true true true
    ·
      apply affine_between (fun x => residual lam l0 u1 x p3 p4)
        (fun x => residual_affine2 lam l0 u1 x p3 p4) l2 u2 p2 hl2 hu2
      ·
        apply affine_between (fun x => residual lam l0 u1 l2 x p4)
          (fun x => residual_affine3 lam l0 u1 l2 x p4) l3 u3 p3 hl3 hu3
        ·
          apply affine_between (fun x => residual lam l0 u1 l2 l3 x)
            (fun x => residual_affine4 lam l0 u1 l2 l3 x) l4 u4 p4 hl4 hu4
          ·
            exact hv false true false false false
          ·
            exact hv false true false false true
        ·
          apply affine_between (fun x => residual lam l0 u1 l2 u3 x)
            (fun x => residual_affine4 lam l0 u1 l2 u3 x) l4 u4 p4 hl4 hu4
          ·
            exact hv false true false true false
          ·
            exact hv false true false true true
      ·
        apply affine_between (fun x => residual lam l0 u1 u2 x p4)
          (fun x => residual_affine3 lam l0 u1 u2 x p4) l3 u3 p3 hl3 hu3
        ·
          apply affine_between (fun x => residual lam l0 u1 u2 l3 x)
            (fun x => residual_affine4 lam l0 u1 u2 l3 x) l4 u4 p4 hl4 hu4
          ·
            exact hv false true true false false
          ·
            exact hv false true true false true
        ·
          apply affine_between (fun x => residual lam l0 u1 u2 u3 x)
            (fun x => residual_affine4 lam l0 u1 u2 u3 x) l4 u4 p4 hl4 hu4
          ·
            exact hv false true true true false
          ·
            exact hv false true true true true
  ·
    apply affine_between (fun x => residual lam u0 x p2 p3 p4)
      (fun x => residual_affine1 lam u0 x p2 p3 p4) l1 u1 p1 hl1 hu1
    ·
      apply affine_between (fun x => residual lam u0 l1 x p3 p4)
        (fun x => residual_affine2 lam u0 l1 x p3 p4) l2 u2 p2 hl2 hu2
      ·
        apply affine_between (fun x => residual lam u0 l1 l2 x p4)
          (fun x => residual_affine3 lam u0 l1 l2 x p4) l3 u3 p3 hl3 hu3
        ·
          apply affine_between (fun x => residual lam u0 l1 l2 l3 x)
            (fun x => residual_affine4 lam u0 l1 l2 l3 x) l4 u4 p4 hl4 hu4
          ·
            exact hv true false false false false
          ·
            exact hv true false false false true
        ·
          apply affine_between (fun x => residual lam u0 l1 l2 u3 x)
            (fun x => residual_affine4 lam u0 l1 l2 u3 x) l4 u4 p4 hl4 hu4
          ·
            exact hv true false false true false
          ·
            exact hv true false false true true
      ·
        apply affine_between (fun x => residual lam u0 l1 u2 x p4)
          (fun x => residual_affine3 lam u0 l1 u2 x p4) l3 u3 p3 hl3 hu3
        ·
          apply affine_between (fun x => residual lam u0 l1 u2 l3 x)
            (fun x => residual_affine4 lam u0 l1 u2 l3 x) l4 u4 p4 hl4 hu4
          ·
            exact hv true false true false false
          ·
            exact hv true false true false true
        ·
          apply affine_between (fun x => residual lam u0 l1 u2 u3 x)
            (fun x => residual_affine4 lam u0 l1 u2 u3 x) l4 u4 p4 hl4 hu4
          ·
            exact hv true false true true false
          ·
            exact hv true false true true true
    ·
      apply affine_between (fun x => residual lam u0 u1 x p3 p4)
        (fun x => residual_affine2 lam u0 u1 x p3 p4) l2 u2 p2 hl2 hu2
      ·
        apply affine_between (fun x => residual lam u0 u1 l2 x p4)
          (fun x => residual_affine3 lam u0 u1 l2 x p4) l3 u3 p3 hl3 hu3
        ·
          apply affine_between (fun x => residual lam u0 u1 l2 l3 x)
            (fun x => residual_affine4 lam u0 u1 l2 l3 x) l4 u4 p4 hl4 hu4
          ·
            exact hv true true false false false
          ·
            exact hv true true false false true
        ·
          apply affine_between (fun x => residual lam u0 u1 l2 u3 x)
            (fun x => residual_affine4 lam u0 u1 l2 u3 x) l4 u4 p4 hl4 hu4
          ·
            exact hv true true false true false
          ·
            exact hv true true false true true
      ·
        apply affine_between (fun x => residual lam u0 u1 u2 x p4)
          (fun x => residual_affine3 lam u0 u1 u2 x p4) l3 u3 p3 hl3 hu3
        ·
          apply affine_between (fun x => residual lam u0 u1 u2 l3 x)
            (fun x => residual_affine4 lam u0 u1 u2 l3 x) l4 u4 p4 hl4 hu4
          ·
            exact hv true true true false false
          ·
            exact hv true true true false true
        ·
          apply affine_between (fun x => residual lam u0 u1 u2 u3 x)
            (fun x => residual_affine4 lam u0 u1 u2 u3 x) l4 u4 p4 hl4 hu4
          ·
            exact hv true true true true false
          ·
            exact hv true true true true true
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_rotation1"
private theorem cycle_rotation1 (p0 p1 p2 p3 p4 : ℝ) :
    numerator_cycle p1 p2 p3 p4 p0 = numerator_cycle p0 p1 p2 p3 p4 := by
  dsimp [numerator_cycle]
  ring
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_rotation2"
private theorem cycle_rotation2 (p0 p1 p2 p3 p4 : ℝ) :
    numerator_cycle p2 p3 p4 p0 p1 = numerator_cycle p0 p1 p2 p3 p4 := by
  dsimp [numerator_cycle]
  ring
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_rotation3"
private theorem cycle_rotation3 (p0 p1 p2 p3 p4 : ℝ) :
    numerator_cycle p3 p4 p0 p1 p2 = numerator_cycle p0 p1 p2 p3 p4 := by
  dsimp [numerator_cycle]
  ring
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_rotation4"
private theorem cycle_rotation4 (p0 p1 p2 p3 p4 : ℝ) :
    numerator_cycle p4 p0 p1 p2 p3 = numerator_cycle p0 p1 p2 p3 p4 := by
  dsimp [numerator_cycle]
  ring
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box0"
private theorem cycle_box0 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/2)) (hl1 : 0 ≤ p1) (hu1 : p1 ≤ (1/2)) (hl2 : 0 ≤ p2) (hu2 : p2 ≤ (1/2)) (hl3 : 0 ≤ p3) (hu3 : p3 ≤ (1/2)) (hl4 : 0 ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (599088945/11) p0 p1 p2 p3 p4 0 0 0 0 0 (1/2) (1/2) (1/2) (1/2) 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (599088945/11)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval do IO.println "Checked fast cycle box 0"; (← IO.getStdout).flush
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box1"
private theorem cycle_box1 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/2)) (hl1 : 0 ≤ p1) (hu1 : p1 ≤ (1/2)) (hl2 : 0 ≤ p2) (hu2 : p2 ≤ (1/2)) (hl3 : 0 ≤ p3) (hu3 : p3 ≤ (1/2)) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (2846767651/36) p0 p1 p2 p3 p4 0 0 0 0 (1/2) (1/2) (1/2) (1/2) (1/2) 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (2846767651/36)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box2"
private theorem cycle_box2 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/4)) (hl1 : 0 ≤ p1) (hu1 : p1 ≤ (1/2)) (hl2 : 0 ≤ p2) (hu2 : p2 ≤ (1/2)) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ 1) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (9357308931/64) p0 p1 p2 p3 p4 0 0 0 (1/2) (1/2) (1/4) (1/2) (1/2) 1 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (9357308931/64)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box3"
private theorem cycle_box3 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/4)) (hl1 : 0 ≤ p1) (hu1 : p1 ≤ (1/2)) (hl2 : (1/2) ≤ p2) (hu2 : p2 ≤ 1) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ 1) (hl4 : (1/4) ≤ p4) (hu4 : p4 ≤ (1/2))
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (27895709929/192) p0 p1 p2 p3 p4 0 0 (1/2) (1/2) (1/4) (1/4) (1/2) 1 1 (1/2)
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (27895709929/192)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box4"
private theorem cycle_box4 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/2)) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ 1) (hl2 : (1/2) ≤ p2) (hu2 : p2 ≤ 1) (hl3 : (1/4) ≤ p3) (hu3 : p3 ≤ (1/2)) (hl4 : (1/4) ≤ p4) (hu4 : p4 ≤ (1/2))
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (201261904213/640) p0 p1 p2 p3 p4 0 (1/2) (1/2) (1/4) (1/4) (1/2) 1 1 (1/2) (1/2)
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (201261904213/640)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box5"
private theorem cycle_box5 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/4)) (hl1 : 0 ≤ p1) (hu1 : p1 ≤ (1/2)) (hl2 : (1/2) ≤ p2) (hu2 : p2 ≤ 1) (hl3 : 0 ≤ p3) (hu3 : p3 ≤ (1/2)) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box 199159527 p0 p1 p2 p3 p4 0 0 (1/2) 0 (1/2) (1/4) (1/2) 1 (1/2) 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ 199159527) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box6"
private theorem cycle_box6 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/4)) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ 1) (hl2 : 0 ≤ p2) (hu2 : p2 ≤ (1/2)) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ 1) (hl4 : (1/4) ≤ p4) (hu4 : p4 ≤ (1/2))
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (3447961515/16) p0 p1 p2 p3 p4 0 (1/2) 0 (1/2) (1/4) (1/4) 1 (1/2) 1 (1/2)
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (3447961515/16)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box7"
private theorem cycle_box7 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/4)) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ (3/4)) (hl2 : (1/4) ≤ p2) (hu2 : p2 ≤ (1/2)) (hl3 : (1/4) ≤ p3) (hu3 : p3 ≤ (1/2)) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (1363541641/8) p0 p1 p2 p3 p4 0 (1/2) (1/4) (1/4) (1/2) (1/4) (3/4) (1/2) (1/2) 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (1363541641/8)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box8"
private theorem cycle_box8 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/4)) (hl1 : (3/4) ≤ p1) (hu1 : p1 ≤ 1) (hl2 : (1/4) ≤ p2) (hu2 : p2 ≤ (1/2)) (hl3 : (1/4) ≤ p3) (hu3 : p3 ≤ (1/2)) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (328990866751/1024) p0 p1 p2 p3 p4 0 (3/4) (1/4) (1/4) (1/2) (1/4) 1 (1/2) (1/2) 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (328990866751/1024)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box9"
private theorem cycle_box9 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : (1/4) ≤ p0) (hu0 : p0 ≤ (1/2)) (hl1 : (1/4) ≤ p1) (hu1 : p1 ≤ (1/2)) (hl2 : (1/2) ≤ p2) (hu2 : p2 ≤ (3/4)) (hl3 : (1/4) ≤ p3) (hu3 : p3 ≤ (1/2)) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (84254646297/256) p0 p1 p2 p3 p4 (1/4) (1/4) (1/2) (1/4) (1/2) (1/2) (1/2) (3/4) (1/2) 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (84254646297/256)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box10"
private theorem cycle_box10 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : (1/4) ≤ p0) (hu0 : p0 ≤ (1/2)) (hl1 : (1/4) ≤ p1) (hu1 : p1 ≤ (1/2)) (hl2 : (3/4) ≤ p2) (hu2 : p2 ≤ 1) (hl3 : (1/4) ≤ p3) (hu3 : p3 ≤ (1/2)) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (217295754815/512) p0 p1 p2 p3 p4 (1/4) (1/4) (3/4) (1/4) (1/2) (1/2) (1/2) 1 (1/2) 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (217295754815/512)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box11"
private theorem cycle_box11 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/4)) (hl1 : 0 ≤ p1) (hu1 : p1 ≤ (1/2)) (hl2 : (1/2) ≤ p2) (hu2 : p2 ≤ 1) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ 1) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (26457338439/80) p0 p1 p2 p3 p4 0 0 (1/2) (1/2) (1/2) (1/4) (1/2) 1 1 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (26457338439/80)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box12"
private theorem cycle_box12 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/4)) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ 1) (hl2 : (1/2) ≤ p2) (hu2 : p2 ≤ 1) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ 1) (hl4 : (1/4) ≤ p4) (hu4 : p4 ≤ (1/2))
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (89607071961/256) p0 p1 p2 p3 p4 0 (1/2) (1/2) (1/2) (1/4) (1/4) 1 1 1 (1/2)
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (89607071961/256)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box13"
private theorem cycle_box13 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : (1/4) ≤ p0) (hu0 : p0 ≤ (1/2)) (hl1 : (1/4) ≤ p1) (hu1 : p1 ≤ (1/2)) (hl2 : (1/2) ≤ p2) (hu2 : p2 ≤ (3/4)) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ (3/4)) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (40245777989/96) p0 p1 p2 p3 p4 (1/4) (1/4) (1/2) (1/2) (1/2) (1/2) (1/2) (3/4) (3/4) 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (40245777989/96)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box14"
private theorem cycle_box14 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : (1/4) ≤ p0) (hu0 : p0 ≤ (1/2)) (hl1 : (1/4) ≤ p1) (hu1 : p1 ≤ (1/2)) (hl2 : (1/2) ≤ p2) (hu2 : p2 ≤ (3/4)) (hl3 : (3/4) ≤ p3) (hu3 : p3 ≤ 1) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (68359447915/128) p0 p1 p2 p3 p4 (1/4) (1/4) (1/2) (3/4) (1/2) (1/2) (1/2) (3/4) 1 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (68359447915/128)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box15"
private theorem cycle_box15 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : (1/4) ≤ p0) (hu0 : p0 ≤ (1/2)) (hl1 : (1/4) ≤ p1) (hu1 : p1 ≤ (1/2)) (hl2 : (3/4) ≤ p2) (hu2 : p2 ≤ 1) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ 1) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (142465602367/256) p0 p1 p2 p3 p4 (1/4) (1/4) (3/4) (1/2) (1/2) (1/2) (1/2) 1 1 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (142465602367/256)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box16"
private theorem cycle_box16 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/4)) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ (3/4)) (hl2 : 0 ≤ p2) (hu2 : p2 ≤ (1/4)) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ 1) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (283177244261/1280) p0 p1 p2 p3 p4 0 (1/2) 0 (1/2) (1/2) (1/4) (3/4) (1/4) 1 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (283177244261/1280)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box17"
private theorem cycle_box17 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/4)) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ (3/4)) (hl2 : (1/4) ≤ p2) (hu2 : p2 ≤ (1/2)) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ 1) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (264404656589/768) p0 p1 p2 p3 p4 0 (1/2) (1/4) (1/2) (1/2) (1/4) (3/4) (1/2) 1 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (264404656589/768)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box18"
private theorem cycle_box18 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/4)) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ (3/4)) (hl2 : (1/2) ≤ p2) (hu2 : p2 ≤ 1) (hl3 : 0 ≤ p3) (hu3 : p3 ≤ (1/4)) (hl4 : (3/4) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (18776981939/64) p0 p1 p2 p3 p4 0 (1/2) (1/2) 0 (3/4) (1/4) (3/4) 1 (1/4) 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (18776981939/64)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box19"
private theorem cycle_box19 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/4)) (hl1 : (3/4) ≤ p1) (hu1 : p1 ≤ 1) (hl2 : 0 ≤ p2) (hu2 : p2 ≤ (1/4)) (hl3 : (3/4) ≤ p3) (hu3 : p3 ≤ 1) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (36860572183/96) p0 p1 p2 p3 p4 0 (3/4) 0 (3/4) (1/2) (1/4) 1 (1/4) 1 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (36860572183/96)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box20"
private theorem cycle_box20 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/4)) (hl1 : (3/4) ≤ p1) (hu1 : p1 ≤ 1) (hl2 : (1/4) ≤ p2) (hu2 : p2 ≤ (1/2)) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ (3/4)) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (160558853327/384) p0 p1 p2 p3 p4 0 (3/4) (1/4) (1/2) (1/2) (1/4) 1 (1/2) (3/4) 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (160558853327/384)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval do IO.println "Checked fast cycle box 20"; (← IO.getStdout).flush
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box21"
private theorem cycle_box21 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/4)) (hl1 : (3/4) ≤ p1) (hu1 : p1 ≤ 1) (hl2 : (1/4) ≤ p2) (hu2 : p2 ≤ (1/2)) (hl3 : (3/4) ≤ p3) (hu3 : p3 ≤ 1) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (268373360957/512) p0 p1 p2 p3 p4 0 (3/4) (1/4) (3/4) (1/2) (1/4) 1 (1/2) 1 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (268373360957/512)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box22"
private theorem cycle_box22 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/4)) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ (3/4)) (hl2 : (1/2) ≤ p2) (hu2 : p2 ≤ (3/4)) (hl3 : (1/4) ≤ p3) (hu3 : p3 ≤ (1/2)) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (166908933775/512) p0 p1 p2 p3 p4 0 (1/2) (1/2) (1/4) (1/2) (1/4) (3/4) (3/4) (1/2) 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (166908933775/512)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box23"
private theorem cycle_box23 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/4)) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ (3/4)) (hl2 : (3/4) ≤ p2) (hu2 : p2 ≤ 1) (hl3 : (1/4) ≤ p3) (hu3 : p3 ≤ (1/2)) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (53966573075/128) p0 p1 p2 p3 p4 0 (1/2) (3/4) (1/4) (1/2) (1/4) (3/4) 1 (1/2) 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (53966573075/128)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box24"
private theorem cycle_box24 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/4)) (hl1 : (3/4) ≤ p1) (hu1 : p1 ≤ 1) (hl2 : (1/2) ≤ p2) (hu2 : p2 ≤ (3/4)) (hl3 : (1/4) ≤ p3) (hu3 : p3 ≤ (1/2)) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (163901834059/384) p0 p1 p2 p3 p4 0 (3/4) (1/2) (1/4) (1/2) (1/4) 1 (3/4) (1/2) 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (163901834059/384)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box25"
private theorem cycle_box25 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/4)) (hl1 : (3/4) ≤ p1) (hu1 : p1 ≤ 1) (hl2 : (3/4) ≤ p2) (hu2 : p2 ≤ 1) (hl3 : (1/4) ≤ p3) (hu3 : p3 ≤ (1/2)) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (281745283885/512) p0 p1 p2 p3 p4 0 (3/4) (3/4) (1/4) (1/2) (1/4) 1 1 (1/2) 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (281745283885/512)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box26"
private theorem cycle_box26 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : (1/4) ≤ p0) (hu0 : p0 ≤ (1/2)) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ (3/4)) (hl2 : (1/4) ≤ p2) (hu2 : p2 ≤ (1/2)) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ (3/4)) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ (3/4))
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (49442743873/128) p0 p1 p2 p3 p4 (1/4) (1/2) (1/4) (1/2) (1/2) (1/2) (3/4) (1/2) (3/4) (3/4)
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (49442743873/128)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box27"
private theorem cycle_box27 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : (1/4) ≤ p0) (hu0 : p0 ≤ (1/2)) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ (3/4)) (hl2 : (1/4) ≤ p2) (hu2 : p2 ≤ (1/2)) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ (3/4)) (hl4 : (3/4) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (62673749901/128) p0 p1 p2 p3 p4 (1/4) (1/2) (1/4) (1/2) (3/4) (1/2) (3/4) (1/2) (3/4) 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (62673749901/128)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box28"
private theorem cycle_box28 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : (1/4) ≤ p0) (hu0 : p0 ≤ (1/2)) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ (3/4)) (hl2 : (1/4) ≤ p2) (hu2 : p2 ≤ (1/2)) (hl3 : (3/4) ≤ p3) (hu3 : p3 ≤ 1) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (66687957549/128) p0 p1 p2 p3 p4 (1/4) (1/2) (1/4) (3/4) (1/2) (1/2) (3/4) (1/2) 1 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (66687957549/128)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box29"
private theorem cycle_box29 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : (1/4) ≤ p0) (hu0 : p0 ≤ (1/2)) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ (3/4)) (hl2 : (1/2) ≤ p2) (hu2 : p2 ≤ (3/4)) (hl3 : (1/4) ≤ p3) (hu3 : p3 ≤ (1/2)) (hl4 : (3/4) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (124566858697/256) p0 p1 p2 p3 p4 (1/4) (1/2) (1/2) (1/4) (3/4) (1/2) (3/4) (3/4) (1/2) 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (124566858697/256)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box30"
private theorem cycle_box30 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : (1/4) ≤ p0) (hu0 : p0 ≤ (1/2)) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ (3/4)) (hl2 : (3/4) ≤ p2) (hu2 : p2 ≤ 1) (hl3 : (1/4) ≤ p3) (hu3 : p3 ≤ (1/2)) (hl4 : (3/4) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (331588762075/512) p0 p1 p2 p3 p4 (1/4) (1/2) (3/4) (1/4) (3/4) (1/2) (3/4) 1 (1/2) 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (331588762075/512)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box31"
private theorem cycle_box31 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : (1/4) ≤ p0) (hu0 : p0 ≤ (1/2)) (hl1 : (3/4) ≤ p1) (hu1 : p1 ≤ 1) (hl2 : (1/4) ≤ p2) (hu2 : p2 ≤ (1/2)) (hl3 : (3/4) ≤ p3) (hu3 : p3 ≤ 1) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (349896712795/512) p0 p1 p2 p3 p4 (1/4) (3/4) (1/4) (3/4) (1/2) (1/2) 1 (1/2) 1 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (349896712795/512)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box32"
private theorem cycle_box32 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/4)) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ (3/4)) (hl2 : (1/2) ≤ p2) (hu2 : p2 ≤ (3/4)) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ 1) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (226787382427/512) p0 p1 p2 p3 p4 0 (1/2) (1/2) (1/2) (1/2) (1/4) (3/4) (3/4) 1 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (226787382427/512)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box33"
private theorem cycle_box33 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/4)) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ (3/4)) (hl2 : (3/4) ≤ p2) (hu2 : p2 ≤ 1) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ 1) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (73783574657/128) p0 p1 p2 p3 p4 0 (1/2) (3/4) (1/2) (1/2) (1/4) (3/4) 1 1 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (73783574657/128)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box34"
private theorem cycle_box34 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/4)) (hl1 : (3/4) ≤ p1) (hu1 : p1 ≤ 1) (hl2 : (1/2) ≤ p2) (hu2 : p2 ≤ (3/4)) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ 1) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (72846805331/128) p0 p1 p2 p3 p4 0 (3/4) (1/2) (1/2) (1/2) (1/4) 1 (3/4) 1 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (72846805331/128)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box35"
private theorem cycle_box35 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : 0 ≤ p0) (hu0 : p0 ≤ (1/4)) (hl1 : (3/4) ≤ p1) (hu1 : p1 ≤ 1) (hl2 : (3/4) ≤ p2) (hu2 : p2 ≤ 1) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ 1) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (326187345271/384) p0 p1 p2 p3 p4 0 (3/4) (3/4) (1/2) (1/2) (1/4) 1 1 1 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (326187345271/384)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box36"
private theorem cycle_box36 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : (1/4) ≤ p0) (hu0 : p0 ≤ (1/2)) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ (3/4)) (hl2 : (1/2) ≤ p2) (hu2 : p2 ≤ (3/4)) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ (3/4)) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ (3/4))
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (762359604445/1536) p0 p1 p2 p3 p4 (1/4) (1/2) (1/2) (1/2) (1/2) (1/2) (3/4) (3/4) (3/4) (3/4)
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (762359604445/1536)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box37"
private theorem cycle_box37 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : (1/4) ≤ p0) (hu0 : p0 ≤ (1/2)) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ (3/4)) (hl2 : (1/2) ≤ p2) (hu2 : p2 ≤ (3/4)) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ (3/4)) (hl4 : (3/4) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (676257328931/1024) p0 p1 p2 p3 p4 (1/4) (1/2) (1/2) (1/2) (3/4) (1/2) (3/4) (3/4) (3/4) 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (676257328931/1024)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box38"
private theorem cycle_box38 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : (1/4) ≤ p0) (hu0 : p0 ≤ (1/2)) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ (3/4)) (hl2 : (1/2) ≤ p2) (hu2 : p2 ≤ (3/4)) (hl3 : (3/4) ≤ p3) (hu3 : p3 ≤ 1) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (465645475979/640) p0 p1 p2 p3 p4 (1/4) (1/2) (1/2) (3/4) (1/2) (1/2) (3/4) (3/4) 1 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (465645475979/640)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box39"
private theorem cycle_box39 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : (1/4) ≤ p0) (hu0 : p0 ≤ (1/2)) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ (3/4)) (hl2 : (3/4) ≤ p2) (hu2 : p2 ≤ 1) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ 1) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (292265379407/384) p0 p1 p2 p3 p4 (1/4) (1/2) (3/4) (1/2) (1/2) (1/2) (3/4) 1 1 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (292265379407/384)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box40"
private theorem cycle_box40 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : (1/4) ≤ p0) (hu0 : p0 ≤ (1/2)) (hl1 : (3/4) ≤ p1) (hu1 : p1 ≤ 1) (hl2 : (1/2) ≤ p2) (hu2 : p2 ≤ (3/4)) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ 1) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (94525767703/128) p0 p1 p2 p3 p4 (1/4) (3/4) (1/2) (1/2) (1/2) (1/2) 1 (3/4) 1 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (94525767703/128)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval do IO.println "Checked fast cycle box 40"; (← IO.getStdout).flush
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box41"
private theorem cycle_box41 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : (1/4) ≤ p0) (hu0 : p0 ≤ (1/2)) (hl1 : (3/4) ≤ p1) (hu1 : p1 ≤ 1) (hl2 : (3/4) ≤ p2) (hu2 : p2 ≤ 1) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ 1) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (5415420000/7) p0 p1 p2 p3 p4 (1/4) (3/4) (3/4) (1/2) (1/2) (1/2) 1 1 1 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (5415420000/7)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box42"
private theorem cycle_box42 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : (1/2) ≤ p0) (hu0 : p0 ≤ (3/4)) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ (3/4)) (hl2 : (1/2) ≤ p2) (hu2 : p2 ≤ (3/4)) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ (3/4)) (hl4 : (1/2) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (1732309412141/2560) p0 p1 p2 p3 p4 (1/2) (1/2) (1/2) (1/2) (1/2) (3/4) (3/4) (3/4) (3/4) 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (1732309412141/2560)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box43"
private theorem cycle_box43 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : (1/2) ≤ p0) (hu0 : p0 ≤ 1) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ (3/4)) (hl2 : (1/2) ≤ p2) (hu2 : p2 ≤ (3/4)) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ (3/4)) (hl4 : (3/4) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (92179489139/128) p0 p1 p2 p3 p4 (1/2) (1/2) (1/2) (1/2) (3/4) 1 (3/4) (3/4) (3/4) 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (92179489139/128)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box44"
private theorem cycle_box44 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : (1/2) ≤ p0) (hu0 : p0 ≤ 1) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ 1) (hl2 : (1/2) ≤ p2) (hu2 : p2 ≤ (3/4)) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ (3/4)) (hl4 : (3/4) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (5631357175/7) p0 p1 p2 p3 p4 (1/2) (1/2) (1/2) (1/2) (3/4) 1 1 (3/4) (3/4) 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (5631357175/7)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box45"
private theorem cycle_box45 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : (1/2) ≤ p0) (hu0 : p0 ≤ 1) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ 1) (hl2 : (1/2) ≤ p2) (hu2 : p2 ≤ 1) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ (3/4)) (hl4 : (3/4) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box 905963750 p0 p1 p2 p3 p4 (1/2) (1/2) (1/2) (1/2) (3/4) 1 1 1 (3/4) 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ 905963750) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "private theorem cycle_box46"
private theorem cycle_box46 (p0 p1 p2 p3 p4 : ℝ)
    (hl0 : (1/2) ≤ p0) (hu0 : p0 ≤ 1) (hl1 : (1/2) ≤ p1) (hu1 : p1 ≤ 1) (hl2 : (1/2) ≤ p2) (hu2 : p2 ≤ 1) (hl3 : (1/2) ≤ p3) (hu3 : p3 ≤ 1) (hl4 : (3/4) ≤ p4) (hu4 : p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hr := residual_box (9080000000/9) p0 p1 p2 p3 p4 (1/2) (1/2) (1/2) (1/2) (3/4) 1 1 1 1 1
    hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 (by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        norm_num [residual,numerator_cycle])
  have hc : 0 ≤ 11-4*(p0+p1+p2+p3+p4) := by linarith
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ (9080000000/9)) hc
  dsimp only [residual] at hr
  linarith only [hr,hm]
#eval IO.FS.writeFile ".lake/pentagon-cycle-progress.txt" "theorem cycle_nonnegative"
theorem cycle_nonnegative (p0 p1 p2 p3 p4 : ℝ)
    (hp0 : 0 ≤ p0 ∧ p0 ≤ 1) (hp1 : 0 ≤ p1 ∧ p1 ≤ 1) (hp2 : 0 ≤ p2 ∧ p2 ≤ 1) (hp3 : 0 ≤ p3 ∧ p3 ≤ 1) (hp4 : 0 ≤ p4 ∧ p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_cycle p0 p1 p2 p3 p4 := by
  have hp0l := hp0.1
  have hp0u := hp0.2
  have hp1l := hp1.1
  have hp1u := hp1.2
  have hp2l := hp2.1
  have hp2u := hp2.2
  have hp3l := hp3.1
  have hp3u := hp3.2
  have hp4l := hp4.1
  have hp4u := hp4.2
  by_cases hs1 : p0 ≤ (1/2)
  ·
    by_cases hs2 : p1 ≤ (1/2)
    ·
      by_cases hs3 : p2 ≤ (1/2)
      ·
        by_cases hs4 : p3 ≤ (1/2)
        ·
          apply cycle_box0
          all_goals first | assumption | linarith only [hcap]
        ·
          have hlo4 : (1/2) ≤ p3 := le_of_lt (lt_of_not_ge hs4)
          by_cases hs5 : p4 ≤ (1/2)
          ·
            rw [←cycle_rotation4 p0 p1 p2 p3 p4]
            apply cycle_box1
            all_goals first | assumption | linarith only [hcap]
          ·
            have hlo5 : (1/2) ≤ p4 := le_of_lt (lt_of_not_ge hs5)
            by_cases hs6 : p0 ≤ (1/4)
            ·
              apply cycle_box2
              all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p0 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p1 ≤ (1/4)
              ·
                rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                apply cycle_box3
                all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (1/4) ≤ p1 := le_of_lt (lt_of_not_ge hs7)
                rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                apply cycle_box4
                all_goals first | assumption | linarith only [hcap]
      ·
        have hlo3 : (1/2) ≤ p2 := le_of_lt (lt_of_not_ge hs3)
        by_cases hs4 : p3 ≤ (1/2)
        ·
          by_cases hs5 : p4 ≤ (1/2)
          ·
            rw [←cycle_rotation3 p0 p1 p2 p3 p4]
            apply cycle_box1
            all_goals first | assumption | linarith only [hcap]
          ·
            have hlo5 : (1/2) ≤ p4 := le_of_lt (lt_of_not_ge hs5)
            by_cases hs6 : p0 ≤ (1/4)
            ·
              apply cycle_box5
              all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p0 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p1 ≤ (1/4)
              ·
                rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                apply cycle_box6
                all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (1/4) ≤ p1 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p3 ≤ (1/4)
                ·
                  by_cases hs9 : p4 ≤ (3/4)
                  ·
                    rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                    apply cycle_box7
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p4 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                    apply cycle_box8
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (1/4) ≤ p3 := le_of_lt (lt_of_not_ge hs8)
                  by_cases hs9 : p2 ≤ (3/4)
                  ·
                    apply cycle_box9
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs9)
                    apply cycle_box10
                    all_goals first | assumption | linarith only [hcap]
        ·
          have hlo4 : (1/2) ≤ p3 := le_of_lt (lt_of_not_ge hs4)
          by_cases hs5 : p4 ≤ (1/2)
          ·
            by_cases hs6 : p4 ≤ (1/4)
            ·
              rw [←cycle_rotation4 p0 p1 p2 p3 p4]
              apply cycle_box2
              all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p4 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p0 ≤ (1/4)
              ·
                apply cycle_box3
                all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (1/4) ≤ p0 := le_of_lt (lt_of_not_ge hs7)
                rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                apply cycle_box4
                all_goals first | assumption | linarith only [hcap]
          ·
            have hlo5 : (1/2) ≤ p4 := le_of_lt (lt_of_not_ge hs5)
            by_cases hs6 : p0 ≤ (1/4)
            ·
              apply cycle_box11
              all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p0 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p1 ≤ (1/4)
              ·
                rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                apply cycle_box12
                all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (1/4) ≤ p1 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p2 ≤ (3/4)
                ·
                  by_cases hs9 : p3 ≤ (3/4)
                  ·
                    apply cycle_box13
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs9)
                    apply cycle_box14
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs8)
                  apply cycle_box15
                  all_goals first | assumption | linarith only [hcap]
    ·
      have hlo2 : (1/2) ≤ p1 := le_of_lt (lt_of_not_ge hs2)
      by_cases hs3 : p2 ≤ (1/2)
      ·
        by_cases hs4 : p3 ≤ (1/2)
        ·
          by_cases hs5 : p4 ≤ (1/2)
          ·
            rw [←cycle_rotation2 p0 p1 p2 p3 p4]
            apply cycle_box1
            all_goals first | assumption | linarith only [hcap]
          ·
            have hlo5 : (1/2) ≤ p4 := le_of_lt (lt_of_not_ge hs5)
            by_cases hs6 : p2 ≤ (1/4)
            ·
              rw [←cycle_rotation2 p0 p1 p2 p3 p4]
              apply cycle_box5
              all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p2 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p3 ≤ (1/4)
              ·
                rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                apply cycle_box6
                all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (1/4) ≤ p3 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p0 ≤ (1/4)
                ·
                  by_cases hs9 : p1 ≤ (3/4)
                  ·
                    apply cycle_box7
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs9)
                    apply cycle_box8
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (1/4) ≤ p0 := le_of_lt (lt_of_not_ge hs8)
                  by_cases hs9 : p4 ≤ (3/4)
                  ·
                    rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                    apply cycle_box9
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p4 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                    apply cycle_box10
                    all_goals first | assumption | linarith only [hcap]
        ·
          have hlo4 : (1/2) ≤ p3 := le_of_lt (lt_of_not_ge hs4)
          by_cases hs5 : p4 ≤ (1/2)
          ·
            by_cases hs6 : p4 ≤ (1/4)
            ·
              rw [←cycle_rotation4 p0 p1 p2 p3 p4]
              apply cycle_box5
              all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p4 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p0 ≤ (1/4)
              ·
                apply cycle_box6
                all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (1/4) ≤ p0 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p2 ≤ (1/4)
                ·
                  by_cases hs9 : p3 ≤ (3/4)
                  ·
                    rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                    apply cycle_box7
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                    apply cycle_box8
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (1/4) ≤ p2 := le_of_lt (lt_of_not_ge hs8)
                  by_cases hs9 : p1 ≤ (3/4)
                  ·
                    rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                    apply cycle_box9
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                    apply cycle_box10
                    all_goals first | assumption | linarith only [hcap]
          ·
            have hlo5 : (1/2) ≤ p4 := le_of_lt (lt_of_not_ge hs5)
            by_cases hs6 : p0 ≤ (1/4)
            ·
              by_cases hs7 : p1 ≤ (3/4)
              ·
                by_cases hs8 : p2 ≤ (1/4)
                ·
                  apply cycle_box16
                  all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (1/4) ≤ p2 := le_of_lt (lt_of_not_ge hs8)
                  apply cycle_box17
                  all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p2 ≤ (1/4)
                ·
                  by_cases hs9 : p3 ≤ (3/4)
                  ·
                    rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                    apply cycle_box18
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs9)
                    apply cycle_box19
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (1/4) ≤ p2 := le_of_lt (lt_of_not_ge hs8)
                  by_cases hs9 : p3 ≤ (3/4)
                  ·
                    apply cycle_box20
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs9)
                    apply cycle_box21
                    all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p0 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p2 ≤ (1/4)
              ·
                by_cases hs8 : p3 ≤ (3/4)
                ·
                  by_cases hs9 : p4 ≤ (3/4)
                  ·
                    rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                    apply cycle_box22
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p4 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                    apply cycle_box23
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs8)
                  by_cases hs9 : p4 ≤ (3/4)
                  ·
                    rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                    apply cycle_box24
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p4 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                    apply cycle_box25
                    all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (1/4) ≤ p2 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p1 ≤ (3/4)
                ·
                  by_cases hs9 : p3 ≤ (3/4)
                  ·
                    by_cases hs10 : p4 ≤ (3/4)
                    ·
                      apply cycle_box26
                      all_goals first | assumption | linarith only [hcap]
                    ·
                      have hlo10 : (3/4) ≤ p4 := le_of_lt (lt_of_not_ge hs10)
                      apply cycle_box27
                      all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs9)
                    apply cycle_box28
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs8)
                  by_cases hs9 : p3 ≤ (3/4)
                  ·
                    by_cases hs10 : p4 ≤ (3/4)
                    ·
                      rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                      apply cycle_box29
                      all_goals first | assumption | linarith only [hcap]
                    ·
                      have hlo10 : (3/4) ≤ p4 := le_of_lt (lt_of_not_ge hs10)
                      rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                      apply cycle_box30
                      all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs9)
                    apply cycle_box31
                    all_goals first | assumption | linarith only [hcap]
      ·
        have hlo3 : (1/2) ≤ p2 := le_of_lt (lt_of_not_ge hs3)
        by_cases hs4 : p3 ≤ (1/2)
        ·
          by_cases hs5 : p4 ≤ (1/2)
          ·
            by_cases hs6 : p3 ≤ (1/4)
            ·
              rw [←cycle_rotation3 p0 p1 p2 p3 p4]
              apply cycle_box2
              all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p3 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p4 ≤ (1/4)
              ·
                rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                apply cycle_box3
                all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (1/4) ≤ p4 := le_of_lt (lt_of_not_ge hs7)
                apply cycle_box4
                all_goals first | assumption | linarith only [hcap]
          ·
            have hlo5 : (1/2) ≤ p4 := le_of_lt (lt_of_not_ge hs5)
            by_cases hs6 : p3 ≤ (1/4)
            ·
              by_cases hs7 : p4 ≤ (3/4)
              ·
                by_cases hs8 : p0 ≤ (1/4)
                ·
                  rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                  apply cycle_box16
                  all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (1/4) ≤ p0 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                  apply cycle_box17
                  all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (3/4) ≤ p4 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p0 ≤ (1/4)
                ·
                  by_cases hs9 : p1 ≤ (3/4)
                  ·
                    apply cycle_box18
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                    apply cycle_box19
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (1/4) ≤ p0 := le_of_lt (lt_of_not_ge hs8)
                  by_cases hs9 : p1 ≤ (3/4)
                  ·
                    rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                    apply cycle_box20
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                    apply cycle_box21
                    all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p3 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p0 ≤ (1/4)
              ·
                by_cases hs8 : p1 ≤ (3/4)
                ·
                  by_cases hs9 : p2 ≤ (3/4)
                  ·
                    apply cycle_box22
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs9)
                    apply cycle_box23
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs8)
                  by_cases hs9 : p2 ≤ (3/4)
                  ·
                    apply cycle_box24
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs9)
                    apply cycle_box25
                    all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (1/4) ≤ p0 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p4 ≤ (3/4)
                ·
                  by_cases hs9 : p1 ≤ (3/4)
                  ·
                    by_cases hs10 : p2 ≤ (3/4)
                    ·
                      rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                      apply cycle_box26
                      all_goals first | assumption | linarith only [hcap]
                    ·
                      have hlo10 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs10)
                      rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                      apply cycle_box27
                      all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                    apply cycle_box28
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p4 := le_of_lt (lt_of_not_ge hs8)
                  by_cases hs9 : p1 ≤ (3/4)
                  ·
                    by_cases hs10 : p2 ≤ (3/4)
                    ·
                      apply cycle_box29
                      all_goals first | assumption | linarith only [hcap]
                    ·
                      have hlo10 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs10)
                      apply cycle_box30
                      all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                    apply cycle_box31
                    all_goals first | assumption | linarith only [hcap]
        ·
          have hlo4 : (1/2) ≤ p3 := le_of_lt (lt_of_not_ge hs4)
          by_cases hs5 : p4 ≤ (1/2)
          ·
            by_cases hs6 : p4 ≤ (1/4)
            ·
              rw [←cycle_rotation4 p0 p1 p2 p3 p4]
              apply cycle_box11
              all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p4 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p0 ≤ (1/4)
              ·
                apply cycle_box12
                all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (1/4) ≤ p0 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p1 ≤ (3/4)
                ·
                  by_cases hs9 : p2 ≤ (3/4)
                  ·
                    rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                    apply cycle_box13
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                    apply cycle_box14
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                  apply cycle_box15
                  all_goals first | assumption | linarith only [hcap]
          ·
            have hlo5 : (1/2) ≤ p4 := le_of_lt (lt_of_not_ge hs5)
            by_cases hs6 : p0 ≤ (1/4)
            ·
              by_cases hs7 : p1 ≤ (3/4)
              ·
                by_cases hs8 : p2 ≤ (3/4)
                ·
                  apply cycle_box32
                  all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs8)
                  apply cycle_box33
                  all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p2 ≤ (3/4)
                ·
                  apply cycle_box34
                  all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs8)
                  apply cycle_box35
                  all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p0 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p1 ≤ (3/4)
              ·
                by_cases hs8 : p2 ≤ (3/4)
                ·
                  by_cases hs9 : p3 ≤ (3/4)
                  ·
                    by_cases hs10 : p4 ≤ (3/4)
                    ·
                      apply cycle_box36
                      all_goals first | assumption | linarith only [hcap]
                    ·
                      have hlo10 : (3/4) ≤ p4 := le_of_lt (lt_of_not_ge hs10)
                      apply cycle_box37
                      all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs9)
                    apply cycle_box38
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs8)
                  apply cycle_box39
                  all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p2 ≤ (3/4)
                ·
                  apply cycle_box40
                  all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs8)
                  apply cycle_box41
                  all_goals first | assumption | linarith only [hcap]
  ·
    have hlo1 : (1/2) ≤ p0 := le_of_lt (lt_of_not_ge hs1)
    by_cases hs2 : p1 ≤ (1/2)
    ·
      by_cases hs3 : p2 ≤ (1/2)
      ·
        by_cases hs4 : p3 ≤ (1/2)
        ·
          by_cases hs5 : p4 ≤ (1/2)
          ·
            rw [←cycle_rotation1 p0 p1 p2 p3 p4]
            apply cycle_box1
            all_goals first | assumption | linarith only [hcap]
          ·
            have hlo5 : (1/2) ≤ p4 := le_of_lt (lt_of_not_ge hs5)
            by_cases hs6 : p1 ≤ (1/4)
            ·
              rw [←cycle_rotation1 p0 p1 p2 p3 p4]
              apply cycle_box2
              all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p1 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p2 ≤ (1/4)
              ·
                rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                apply cycle_box3
                all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (1/4) ≤ p2 := le_of_lt (lt_of_not_ge hs7)
                rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                apply cycle_box4
                all_goals first | assumption | linarith only [hcap]
        ·
          have hlo4 : (1/2) ≤ p3 := le_of_lt (lt_of_not_ge hs4)
          by_cases hs5 : p4 ≤ (1/2)
          ·
            by_cases hs6 : p1 ≤ (1/4)
            ·
              rw [←cycle_rotation1 p0 p1 p2 p3 p4]
              apply cycle_box5
              all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p1 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p2 ≤ (1/4)
              ·
                rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                apply cycle_box6
                all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (1/4) ≤ p2 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p4 ≤ (1/4)
                ·
                  by_cases hs9 : p0 ≤ (3/4)
                  ·
                    rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                    apply cycle_box7
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                    apply cycle_box8
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (1/4) ≤ p4 := le_of_lt (lt_of_not_ge hs8)
                  by_cases hs9 : p3 ≤ (3/4)
                  ·
                    rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                    apply cycle_box9
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                    apply cycle_box10
                    all_goals first | assumption | linarith only [hcap]
          ·
            have hlo5 : (1/2) ≤ p4 := le_of_lt (lt_of_not_ge hs5)
            by_cases hs6 : p1 ≤ (1/4)
            ·
              rw [←cycle_rotation1 p0 p1 p2 p3 p4]
              apply cycle_box11
              all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p1 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p2 ≤ (1/4)
              ·
                rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                apply cycle_box12
                all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (1/4) ≤ p2 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p3 ≤ (3/4)
                ·
                  by_cases hs9 : p4 ≤ (3/4)
                  ·
                    rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                    apply cycle_box13
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p4 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                    apply cycle_box14
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                  apply cycle_box15
                  all_goals first | assumption | linarith only [hcap]
      ·
        have hlo3 : (1/2) ≤ p2 := le_of_lt (lt_of_not_ge hs3)
        by_cases hs4 : p3 ≤ (1/2)
        ·
          by_cases hs5 : p4 ≤ (1/2)
          ·
            by_cases hs6 : p3 ≤ (1/4)
            ·
              rw [←cycle_rotation3 p0 p1 p2 p3 p4]
              apply cycle_box5
              all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p3 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p4 ≤ (1/4)
              ·
                rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                apply cycle_box6
                all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (1/4) ≤ p4 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p1 ≤ (1/4)
                ·
                  by_cases hs9 : p2 ≤ (3/4)
                  ·
                    rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                    apply cycle_box7
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                    apply cycle_box8
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (1/4) ≤ p1 := le_of_lt (lt_of_not_ge hs8)
                  by_cases hs9 : p0 ≤ (3/4)
                  ·
                    rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                    apply cycle_box9
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                    apply cycle_box10
                    all_goals first | assumption | linarith only [hcap]
          ·
            have hlo5 : (1/2) ≤ p4 := le_of_lt (lt_of_not_ge hs5)
            by_cases hs6 : p1 ≤ (1/4)
            ·
              by_cases hs7 : p2 ≤ (3/4)
              ·
                by_cases hs8 : p3 ≤ (1/4)
                ·
                  rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                  apply cycle_box16
                  all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (1/4) ≤ p3 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                  apply cycle_box17
                  all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p3 ≤ (1/4)
                ·
                  by_cases hs9 : p4 ≤ (3/4)
                  ·
                    rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                    apply cycle_box18
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p4 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                    apply cycle_box19
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (1/4) ≤ p3 := le_of_lt (lt_of_not_ge hs8)
                  by_cases hs9 : p4 ≤ (3/4)
                  ·
                    rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                    apply cycle_box20
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p4 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                    apply cycle_box21
                    all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p1 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p3 ≤ (1/4)
              ·
                by_cases hs8 : p4 ≤ (3/4)
                ·
                  by_cases hs9 : p0 ≤ (3/4)
                  ·
                    rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                    apply cycle_box22
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                    apply cycle_box23
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p4 := le_of_lt (lt_of_not_ge hs8)
                  by_cases hs9 : p0 ≤ (3/4)
                  ·
                    rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                    apply cycle_box24
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                    apply cycle_box25
                    all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (1/4) ≤ p3 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p2 ≤ (3/4)
                ·
                  by_cases hs9 : p4 ≤ (3/4)
                  ·
                    by_cases hs10 : p0 ≤ (3/4)
                    ·
                      rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                      apply cycle_box26
                      all_goals first | assumption | linarith only [hcap]
                    ·
                      have hlo10 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs10)
                      rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                      apply cycle_box27
                      all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p4 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                    apply cycle_box28
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs8)
                  by_cases hs9 : p4 ≤ (3/4)
                  ·
                    by_cases hs10 : p0 ≤ (3/4)
                    ·
                      rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                      apply cycle_box29
                      all_goals first | assumption | linarith only [hcap]
                    ·
                      have hlo10 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs10)
                      rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                      apply cycle_box30
                      all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p4 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                    apply cycle_box31
                    all_goals first | assumption | linarith only [hcap]
        ·
          have hlo4 : (1/2) ≤ p3 := le_of_lt (lt_of_not_ge hs4)
          by_cases hs5 : p4 ≤ (1/2)
          ·
            by_cases hs6 : p4 ≤ (1/4)
            ·
              by_cases hs7 : p0 ≤ (3/4)
              ·
                by_cases hs8 : p1 ≤ (1/4)
                ·
                  rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                  apply cycle_box16
                  all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (1/4) ≤ p1 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                  apply cycle_box17
                  all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p1 ≤ (1/4)
                ·
                  by_cases hs9 : p2 ≤ (3/4)
                  ·
                    rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                    apply cycle_box18
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                    apply cycle_box19
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (1/4) ≤ p1 := le_of_lt (lt_of_not_ge hs8)
                  by_cases hs9 : p2 ≤ (3/4)
                  ·
                    rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                    apply cycle_box20
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                    apply cycle_box21
                    all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p4 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p1 ≤ (1/4)
              ·
                by_cases hs8 : p2 ≤ (3/4)
                ·
                  by_cases hs9 : p3 ≤ (3/4)
                  ·
                    rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                    apply cycle_box22
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                    apply cycle_box23
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs8)
                  by_cases hs9 : p3 ≤ (3/4)
                  ·
                    rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                    apply cycle_box24
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                    apply cycle_box25
                    all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (1/4) ≤ p1 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p0 ≤ (3/4)
                ·
                  by_cases hs9 : p2 ≤ (3/4)
                  ·
                    by_cases hs10 : p3 ≤ (3/4)
                    ·
                      rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                      apply cycle_box26
                      all_goals first | assumption | linarith only [hcap]
                    ·
                      have hlo10 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs10)
                      rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                      apply cycle_box27
                      all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                    apply cycle_box28
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs8)
                  by_cases hs9 : p2 ≤ (3/4)
                  ·
                    by_cases hs10 : p3 ≤ (3/4)
                    ·
                      rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                      apply cycle_box29
                      all_goals first | assumption | linarith only [hcap]
                    ·
                      have hlo10 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs10)
                      rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                      apply cycle_box30
                      all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                    apply cycle_box31
                    all_goals first | assumption | linarith only [hcap]
          ·
            have hlo5 : (1/2) ≤ p4 := le_of_lt (lt_of_not_ge hs5)
            by_cases hs6 : p1 ≤ (1/4)
            ·
              by_cases hs7 : p2 ≤ (3/4)
              ·
                by_cases hs8 : p3 ≤ (3/4)
                ·
                  rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                  apply cycle_box32
                  all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                  apply cycle_box33
                  all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p3 ≤ (3/4)
                ·
                  rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                  apply cycle_box34
                  all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                  apply cycle_box35
                  all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p1 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p2 ≤ (3/4)
              ·
                by_cases hs8 : p3 ≤ (3/4)
                ·
                  by_cases hs9 : p4 ≤ (3/4)
                  ·
                    by_cases hs10 : p0 ≤ (3/4)
                    ·
                      rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                      apply cycle_box36
                      all_goals first | assumption | linarith only [hcap]
                    ·
                      have hlo10 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs10)
                      rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                      apply cycle_box37
                      all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p4 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                    apply cycle_box38
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                  apply cycle_box39
                  all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p3 ≤ (3/4)
                ·
                  rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                  apply cycle_box40
                  all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation1 p0 p1 p2 p3 p4]
                  apply cycle_box41
                  all_goals first | assumption | linarith only [hcap]
    ·
      have hlo2 : (1/2) ≤ p1 := le_of_lt (lt_of_not_ge hs2)
      by_cases hs3 : p2 ≤ (1/2)
      ·
        by_cases hs4 : p3 ≤ (1/2)
        ·
          by_cases hs5 : p4 ≤ (1/2)
          ·
            by_cases hs6 : p2 ≤ (1/4)
            ·
              rw [←cycle_rotation2 p0 p1 p2 p3 p4]
              apply cycle_box2
              all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p2 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p3 ≤ (1/4)
              ·
                rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                apply cycle_box3
                all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (1/4) ≤ p3 := le_of_lt (lt_of_not_ge hs7)
                rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                apply cycle_box4
                all_goals first | assumption | linarith only [hcap]
          ·
            have hlo5 : (1/2) ≤ p4 := le_of_lt (lt_of_not_ge hs5)
            by_cases hs6 : p2 ≤ (1/4)
            ·
              rw [←cycle_rotation2 p0 p1 p2 p3 p4]
              apply cycle_box11
              all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p2 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p3 ≤ (1/4)
              ·
                rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                apply cycle_box12
                all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (1/4) ≤ p3 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p4 ≤ (3/4)
                ·
                  by_cases hs9 : p0 ≤ (3/4)
                  ·
                    rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                    apply cycle_box13
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                    apply cycle_box14
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p4 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                  apply cycle_box15
                  all_goals first | assumption | linarith only [hcap]
        ·
          have hlo4 : (1/2) ≤ p3 := le_of_lt (lt_of_not_ge hs4)
          by_cases hs5 : p4 ≤ (1/2)
          ·
            by_cases hs6 : p2 ≤ (1/4)
            ·
              by_cases hs7 : p3 ≤ (3/4)
              ·
                by_cases hs8 : p4 ≤ (1/4)
                ·
                  rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                  apply cycle_box16
                  all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (1/4) ≤ p4 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                  apply cycle_box17
                  all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p4 ≤ (1/4)
                ·
                  by_cases hs9 : p0 ≤ (3/4)
                  ·
                    rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                    apply cycle_box18
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                    apply cycle_box19
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (1/4) ≤ p4 := le_of_lt (lt_of_not_ge hs8)
                  by_cases hs9 : p0 ≤ (3/4)
                  ·
                    rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                    apply cycle_box20
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                    apply cycle_box21
                    all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p2 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p4 ≤ (1/4)
              ·
                by_cases hs8 : p0 ≤ (3/4)
                ·
                  by_cases hs9 : p1 ≤ (3/4)
                  ·
                    rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                    apply cycle_box22
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                    apply cycle_box23
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs8)
                  by_cases hs9 : p1 ≤ (3/4)
                  ·
                    rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                    apply cycle_box24
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                    apply cycle_box25
                    all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (1/4) ≤ p4 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p3 ≤ (3/4)
                ·
                  by_cases hs9 : p0 ≤ (3/4)
                  ·
                    by_cases hs10 : p1 ≤ (3/4)
                    ·
                      rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                      apply cycle_box26
                      all_goals first | assumption | linarith only [hcap]
                    ·
                      have hlo10 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs10)
                      rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                      apply cycle_box27
                      all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                    apply cycle_box28
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs8)
                  by_cases hs9 : p0 ≤ (3/4)
                  ·
                    by_cases hs10 : p1 ≤ (3/4)
                    ·
                      rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                      apply cycle_box29
                      all_goals first | assumption | linarith only [hcap]
                    ·
                      have hlo10 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs10)
                      rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                      apply cycle_box30
                      all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                    apply cycle_box31
                    all_goals first | assumption | linarith only [hcap]
          ·
            have hlo5 : (1/2) ≤ p4 := le_of_lt (lt_of_not_ge hs5)
            by_cases hs6 : p2 ≤ (1/4)
            ·
              by_cases hs7 : p3 ≤ (3/4)
              ·
                by_cases hs8 : p4 ≤ (3/4)
                ·
                  rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                  apply cycle_box32
                  all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p4 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                  apply cycle_box33
                  all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p4 ≤ (3/4)
                ·
                  rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                  apply cycle_box34
                  all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p4 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                  apply cycle_box35
                  all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p2 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p3 ≤ (3/4)
              ·
                by_cases hs8 : p4 ≤ (3/4)
                ·
                  by_cases hs9 : p0 ≤ (3/4)
                  ·
                    by_cases hs10 : p1 ≤ (3/4)
                    ·
                      rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                      apply cycle_box36
                      all_goals first | assumption | linarith only [hcap]
                    ·
                      have hlo10 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs10)
                      rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                      apply cycle_box37
                      all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                    apply cycle_box38
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p4 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                  apply cycle_box39
                  all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p4 ≤ (3/4)
                ·
                  rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                  apply cycle_box40
                  all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p4 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                  apply cycle_box41
                  all_goals first | assumption | linarith only [hcap]
      ·
        have hlo3 : (1/2) ≤ p2 := le_of_lt (lt_of_not_ge hs3)
        by_cases hs4 : p3 ≤ (1/2)
        ·
          by_cases hs5 : p4 ≤ (1/2)
          ·
            by_cases hs6 : p3 ≤ (1/4)
            ·
              rw [←cycle_rotation3 p0 p1 p2 p3 p4]
              apply cycle_box11
              all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p3 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p4 ≤ (1/4)
              ·
                rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                apply cycle_box12
                all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (1/4) ≤ p4 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p0 ≤ (3/4)
                ·
                  by_cases hs9 : p1 ≤ (3/4)
                  ·
                    rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                    apply cycle_box13
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                    apply cycle_box14
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                  apply cycle_box15
                  all_goals first | assumption | linarith only [hcap]
          ·
            have hlo5 : (1/2) ≤ p4 := le_of_lt (lt_of_not_ge hs5)
            by_cases hs6 : p3 ≤ (1/4)
            ·
              by_cases hs7 : p4 ≤ (3/4)
              ·
                by_cases hs8 : p0 ≤ (3/4)
                ·
                  rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                  apply cycle_box32
                  all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                  apply cycle_box33
                  all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (3/4) ≤ p4 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p0 ≤ (3/4)
                ·
                  rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                  apply cycle_box34
                  all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                  apply cycle_box35
                  all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p3 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p4 ≤ (3/4)
              ·
                by_cases hs8 : p0 ≤ (3/4)
                ·
                  by_cases hs9 : p1 ≤ (3/4)
                  ·
                    by_cases hs10 : p2 ≤ (3/4)
                    ·
                      rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                      apply cycle_box36
                      all_goals first | assumption | linarith only [hcap]
                    ·
                      have hlo10 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs10)
                      rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                      apply cycle_box37
                      all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                    apply cycle_box38
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                  apply cycle_box39
                  all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (3/4) ≤ p4 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p0 ≤ (3/4)
                ·
                  rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                  apply cycle_box40
                  all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                  apply cycle_box41
                  all_goals first | assumption | linarith only [hcap]
        ·
          have hlo4 : (1/2) ≤ p3 := le_of_lt (lt_of_not_ge hs4)
          by_cases hs5 : p4 ≤ (1/2)
          ·
            by_cases hs6 : p4 ≤ (1/4)
            ·
              by_cases hs7 : p0 ≤ (3/4)
              ·
                by_cases hs8 : p1 ≤ (3/4)
                ·
                  rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                  apply cycle_box32
                  all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                  apply cycle_box33
                  all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p1 ≤ (3/4)
                ·
                  rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                  apply cycle_box34
                  all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                  apply cycle_box35
                  all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (1/4) ≤ p4 := le_of_lt (lt_of_not_ge hs6)
              by_cases hs7 : p0 ≤ (3/4)
              ·
                by_cases hs8 : p1 ≤ (3/4)
                ·
                  by_cases hs9 : p2 ≤ (3/4)
                  ·
                    by_cases hs10 : p3 ≤ (3/4)
                    ·
                      rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                      apply cycle_box36
                      all_goals first | assumption | linarith only [hcap]
                    ·
                      have hlo10 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs10)
                      rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                      apply cycle_box37
                      all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                    apply cycle_box38
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                  apply cycle_box39
                  all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs7)
                by_cases hs8 : p1 ≤ (3/4)
                ·
                  rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                  apply cycle_box40
                  all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                  apply cycle_box41
                  all_goals first | assumption | linarith only [hcap]
          ·
            have hlo5 : (1/2) ≤ p4 := le_of_lt (lt_of_not_ge hs5)
            by_cases hs6 : p0 ≤ (3/4)
            ·
              by_cases hs7 : p1 ≤ (3/4)
              ·
                by_cases hs8 : p2 ≤ (3/4)
                ·
                  by_cases hs9 : p3 ≤ (3/4)
                  ·
                    apply cycle_box42
                    all_goals first | assumption | linarith only [hcap]
                  ·
                    have hlo9 : (3/4) ≤ p3 := le_of_lt (lt_of_not_ge hs9)
                    rw [←cycle_rotation4 p0 p1 p2 p3 p4]
                    apply cycle_box43
                    all_goals first | assumption | linarith only [hcap]
                ·
                  have hlo8 : (3/4) ≤ p2 := le_of_lt (lt_of_not_ge hs8)
                  rw [←cycle_rotation3 p0 p1 p2 p3 p4]
                  apply cycle_box44
                  all_goals first | assumption | linarith only [hcap]
              ·
                have hlo7 : (3/4) ≤ p1 := le_of_lt (lt_of_not_ge hs7)
                rw [←cycle_rotation2 p0 p1 p2 p3 p4]
                apply cycle_box45
                all_goals first | assumption | linarith only [hcap]
            ·
              have hlo6 : (3/4) ≤ p0 := le_of_lt (lt_of_not_ge hs6)
              rw [←cycle_rotation1 p0 p1 p2 p3 p4]
              apply cycle_box46
              all_goals first | assumption | linarith only [hcap]
end
end Jacobson.Pentagon.CyclicDensity

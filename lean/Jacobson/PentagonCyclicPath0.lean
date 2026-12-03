import Mathlib.Tactic

namespace Jacobson.Pentagon.CyclicDensity
noncomputable section
set_option maxHeartbeats 50000000
set_option maxRecDepth 200000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

def numerator_path0 (p0 p1 p2 p3 p4 : ℝ) : ℝ := 773*((200+109*p1)*((91+109*p1)*(91+109*p2)*(91+109*p3)*(91+109*p4))+(200+109*p4)*((91+109*p1)*(91+109*p2)*(91+109*p3)*(91+109*p4))+(200+109*p4)*(200+109*p1)*(0)) - 5*(200+109*p4)*(200+109*p1)*((91+109*p1)*(91+109*p2)*(91+109*p3)*(91+109*p4))

theorem path0_nonnegative (p0 p1 p2 p3 p4 : ℝ)
    (hp0 : 0 ≤ p0 ∧ p0 ≤ 1) (hp1 : 0 ≤ p1 ∧ p1 ≤ 1) (hp2 : 0 ≤ p2 ∧ p2 ≤ 1) (hp3 : 0 ≤ p3 ∧ p3 ≤ 1) (hp4 : 0 ≤ p4 ∧ p4 ≤ 1)
    (hcap : p0+p1+p2+p3+p4 ≤ (11/4 : ℝ)) :
    0 ≤ numerator_path0 p0 p1 p2 p3 p4 := by
  have hb1 : 0 ≤ 309-(200+109*p1) := by linarith [hp1.2]
  have hb4 : 0 ≤ 309-(200+109*p4) := by linarith [hp4.2]
  have hc4 : 0 ≤ 5*(200+109*p4)-773 := by linarith [hp4.1]
  have hbracket : 0 ≤ 773*((200+109*p1)+(200+109*p4))-5*(200+109*p1)*(200+109*p4) := by
    have h := mul_nonneg hb1 hc4
    nlinarith only [h,hb4]
  have hprod : 0 ≤ (91+109*p1)*(91+109*p2)*(91+109*p3)*(91+109*p4) := by
    have h1 := hp1.1
    have h2 := hp2.1
    have h3 := hp3.1
    have h4 := hp4.1
    positivity
  have hid : numerator_path0 p0 p1 p2 p3 p4 =
      ((91+109*p1)*(91+109*p2)*(91+109*p3)*(91+109*p4))*
      (773*((200+109*p1)+(200+109*p4))-5*(200+109*p1)*(200+109*p4)) := by
    dsimp [numerator_path0]
    ring
  rw [hid]
  exact mul_nonneg hprod hbracket
end
end Jacobson.Pentagon.CyclicDensity

import Mathlib.Tactic

/-! Exact ordered-field obligations for the local five-part construction.
These assertions certify its numerical parameters; construction of a
fractional packing in a finite graph is a separate combinatorial theorem. -/
namespace Jacobson.Pentagon

noncomputable section

def goodMin (u H : ℝ) : ℝ := 1/5-u-H
def goodMax (u H : ℝ) : ℝ := 1/5+u+H
def threePartMin (u H : ℝ) : ℝ := 1/5-2/3*(u+H)

def reserveMargin (u γ H β b : ℝ) : ℝ :=
  1 - β * (goodMax u H-b) / (goodMin u H - 2*β*(γ+H-b)) - b / goodMin u H

def paymentMargin (u δ γ H b : ℝ) : ℝ :=
  2 * ((3/10 : ℝ)*(γ-H)/goodMax u H -
    (δ+(H-b)^2)/(goodMin u H)^2) - b/goodMin u H

def LocalNumericalConditions (u δ γ H β B : ℝ) : Prop :=
  0 < H ∧ H < γ ∧ 2*δ < γ^2 ∧
  δ < γ*H-H^2/2 ∧
  0 < goodMin u H ∧
  0 < threePartMin u H ∧
  0 < goodMin u H-2*β*(γ+H) ∧
  1/20 <
    goodMin u H * (3*threePartMin u H-(3-B)*goodMax u H)/2 - δ-H^2 ∧
  0 < reserveMargin u γ H β 0 ∧
  0 < reserveMargin u γ H β H ∧
  0 < paymentMargin u δ γ H 0 ∧
  0 < paymentMargin u δ γ H H

theorem local_parameters_004 :
    LocalNumericalConditions (4/1000) (57/1000000)
      (1472/100000) (46/10000) (773/1000) (11/4) := by
  norm_num [LocalNumericalConditions, goodMin, goodMax, threePartMin,
    reserveMargin, paymentMargin]

theorem local_parameters_0053 :
    LocalNumericalConditions (53/10000) (505/10000000)
      (1386/100000) (433/100000) (773/1000) (11/4) := by
  norm_num [LocalNumericalConditions, goodMin, goodMax, threePartMin,
    reserveMargin, paymentMargin]

/-- A concave quadratic is positive between two positive endpoints. -/
theorem concave_quadratic_positive
    (A L C H b : ℝ) (hA : 0 ≤ A) (hH : 0 < H)
    (hb : 0 ≤ b) (hbH : b ≤ H) (hC : 0 < C)
    (hEnd : 0 < C + L*H-A*H^2) :
    0 < C + L*b-A*b^2 := by
  have hcurv : 0 ≤ A*H*(b*(H-b)) :=
    mul_nonneg (mul_nonneg hA hH.le) (mul_nonneg hb (sub_nonneg.mpr hbH))
  have hchord : 0 < (H-b)*C+b*(C+L*H-A*H^2) := by
    by_cases hb0 : b = 0
    · subst b
      simpa using mul_pos hH hC
    · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr hbH) hC.le) (mul_pos hbpos hEnd)
  have hid :
      H*(C+L*b-A*b^2) =
        (H-b)*C+b*(C+L*H-A*H^2)+A*H*(b*(H-b)) := by ring
  have hmul : 0 < H*(C+L*b-A*b^2) := by linarith
  exact (mul_pos_iff_of_pos_left hH).mp hmul

/-- The refined exceptional-point bound uses the increasing branch of a
concave quadratic, after the crude degree bound has selected that branch. -/
theorem exceptional_mass_bound
    (γ H δ h : ℝ)
    (hH0 : 0 ≤ H) (hHγ : H < γ)
    (hh0 : 0 ≤ h) (hhγ : h < γ)
    (hbudget : γ*h ≤ δ+h^2/2)
    (hlimit : δ ≤ γ*H-H^2/2) : h ≤ H := by
  by_contra hn
  have hlt : H < h := lt_of_not_ge hn
  have hprod : 0 < (h-H)*(2*γ-h-H) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- The two local geometric constants used in the version-three anchor row. -/
theorem geometry_parameters :
    (2114/10000 : ℝ) * (2114/10000-1/5)^2 > (8/15)*(505/10000000) ∧
    (53/10000 : ℝ) > (5/3)*(505/10000000) ∧
    ((53/10000 : ℝ)-(5/3)*(505/10000000))^2 > (8/15)*(505/10000000) ∧
    (3/5 : ℝ)*2000000 = 1200000 ∧
    (3/2 : ℝ)*(2114/10000)*2000000 = 634200 ∧
    (505/10000000 : ℝ)*2000000 = 101 := by norm_num

def reservePolynomial (s a g β b : ℝ) : ℝ :=
  (s-b)*(s-2*β*(g-b))-s*β*(a-b)

theorem reserve_polynomial_positive
    (s a g β H b : ℝ) (hβ : 0 ≤ β) (hH : 0 < H)
    (hb : 0 ≤ b) (hbH : b ≤ H)
    (hzero : 0 < reservePolynomial s a g β 0)
    (hend : 0 < reservePolynomial s a g β H) :
    0 < reservePolynomial s a g β b := by
  have hc : 0 < s*(s-2*β*g)-s*β*a := by
    simpa [reservePolynomial] using hzero
  have he : 0 < s*(s-2*β*g)-s*β*a +
      ((3*β-1)*s+2*β*g)*H-(2*β)*H^2 := by
    convert hend using 1 <;> unfold reservePolynomial <;> ring
  have h := concave_quadratic_positive (2*β) ((3*β-1)*s+2*β*g)
    (s*(s-2*β*g)-s*β*a) H b (by positivity) hH hb hbH hc he
  convert h using 1 <;> unfold reservePolynomial <;> ring

theorem reserve_margin_positive
    (s a g β b : ℝ) (hs : 0 < s) (hden : 0 < s-2*β*(g-b))
    (hpoly : 0 < reservePolynomial s a g β b) :
    0 < 1-β*(a-b)/(s-2*β*(g-b))-b/s := by
  have hid :
      1-β*(a-b)/(s-2*β*(g-b))-b/s =
      reservePolynomial s a g β b / (s*(s-2*β*(g-b))) := by
    unfold reservePolynomial
    generalize ht : s-2*β*(g-b) = den at hden ⊢
    field_simp [ne_of_gt hs, ne_of_gt hden]
    <;> ring
  rw [hid]
  exact div_pos hpoly (mul_pos hs hden)

def paymentPolynomial (s a γ H δ b : ℝ) : ℝ :=
  2*((3/10 : ℝ)*(γ-H)*s^2/a-δ-(H-b)^2)-b*s

theorem payment_polynomial_positive
    (s a γ H δ b : ℝ) (hH : 0 < H)
    (hb : 0 ≤ b) (hbH : b ≤ H)
    (hzero : 0 < paymentPolynomial s a γ H δ 0)
    (hend : 0 < paymentPolynomial s a γ H δ H) :
    0 < paymentPolynomial s a γ H δ b := by
  let C := 2*((3/10 : ℝ)*(γ-H)*s^2/a-δ-H^2)
  have hc : 0 < C := by simpa [C, paymentPolynomial] using hzero
  have he : 0 < C+(4*H-s)*H-2*H^2 := by
    convert hend using 1 <;> unfold C paymentPolynomial <;> ring
  have h := concave_quadratic_positive 2 (4*H-s) C H b
    (by norm_num) hH hb hbH hc he
  convert h using 1 <;> unfold C paymentPolynomial <;> ring

theorem payment_margin_positive
    (s a γ H δ b : ℝ) (hs : 0 < s) (ha : a ≠ 0)
    (hpoly : 0 < paymentPolynomial s a γ H δ b) :
    0 < 2*((3/10 : ℝ)*(γ-H)/a-(δ+(H-b)^2)/s^2)-b/s := by
  have hid :
      2*((3/10 : ℝ)*(γ-H)/a-(δ+(H-b)^2)/s^2)-b/s =
      paymentPolynomial s a γ H δ b / s^2 := by
    unfold paymentPolynomial
    field_simp [ne_of_gt hs, ha]
    <;> ring
  rw [hid]
  exact div_pos hpoly (sq_pos_of_pos hs)

/-- The two endpoint checks cover every possible bad-point mass, rather
than only the finite list of tested endpoints. -/
theorem local_parameters_004_uniform (b : ℝ)
    (hb : 0 ≤ b) (hbH : b ≤ (46/10000 : ℝ)) :
    0 < reserveMargin (4/1000) (1472/100000) (46/10000) (773/1000) b ∧
    0 < paymentMargin (4/1000) (57/1000000) (1472/100000) (46/10000) b := by
  let s : ℝ := goodMin (4/1000) (46/10000)
  let a : ℝ := goodMax (4/1000) (46/10000)
  have hs : 0 < s := by norm_num [s, goodMin]
  constructor
  · have hpoly := reserve_polynomial_positive s a (1472/100000+46/10000)
      (773/1000) (46/10000) b (by norm_num) (by norm_num) hb hbH
      (by norm_num [s, a, goodMin, goodMax, reservePolynomial])
      (by norm_num [s, a, goodMin, goodMax, reservePolynomial])
    exact reserve_margin_positive s a (1472/100000+46/10000) (773/1000) b hs
      (by dsimp [s, goodMin]; nlinarith) hpoly
  · have hpoly := payment_polynomial_positive s a (1472/100000) (46/10000)
      (57/1000000) b (by norm_num) hb hbH
      (by norm_num [s, a, goodMin, goodMax, paymentPolynomial])
      (by norm_num [s, a, goodMin, goodMax, paymentPolynomial])
    exact payment_margin_positive s a (1472/100000) (46/10000) (57/1000000) b hs
      (by norm_num [a, goodMax]) hpoly

theorem local_parameters_0053_uniform (b : ℝ)
    (hb : 0 ≤ b) (hbH : b ≤ (433/100000:ℝ)) :
    0 < reserveMargin (53/10000) (1386/100000) (433/100000) (773/1000) b ∧
    0 < paymentMargin (53/10000) (505/10000000) (1386/100000) (433/100000) b := by
  let s : ℝ := goodMin (53/10000) (433/100000)
  let a : ℝ := goodMax (53/10000) (433/100000)
  have hs : 0 < s := by norm_num [s,goodMin]
  constructor
  · have hpoly := reserve_polynomial_positive s a (1386/100000+433/100000)
      (773/1000) (433/100000) b (by norm_num) (by norm_num) hb hbH
      (by norm_num [s,a,goodMin,goodMax,reservePolynomial])
      (by norm_num [s,a,goodMin,goodMax,reservePolynomial])
    exact reserve_margin_positive s a (1386/100000+433/100000) (773/1000) b hs
      (by dsimp [s,goodMin]; nlinarith) hpoly
  · have hpoly := payment_polynomial_positive s a (1386/100000) (433/100000)
      (505/10000000) b (by norm_num) hb hbH
      (by norm_num [s,a,goodMin,goodMax,paymentPolynomial])
      (by norm_num [s,a,goodMin,goodMax,paymentPolynomial])
    exact payment_margin_positive s a (1386/100000) (433/100000) (505/10000000) b hs
      (by norm_num [a,goodMax]) hpoly

end
end Jacobson.Pentagon

import Jacobson.EffectiveSupportFinite
import Jacobson.EffectiveSupportProduct

open scoped BigOperators

namespace Jacobson.EffectiveSupport.FiniteCover.FiveClasses

variable {V : Type*} [Fintype V] [DecidableEq V] {G : FiniteCover V}
variable (C : G.FiveClasses)

abbrev GoodClass (i : Fin 5) := {v : V // C.label v = i ∧ good G.low C.root C.label v}

def classBlue (i : Fin 5) (u v : C.GoodClass i) : Bool :=
  decide (u.val ≠ v.val ∧ G.color u.val v.val = true)

theorem classBlue_symm (i : Fin 5) (u v : C.GoodClass i) :
    C.classBlue i u v = C.classBlue i v u := by
  unfold classBlue
  rw [G.color_symm u.val v.val]
  congr 1
  exact propext (and_congr ne_comm Iff.rfl)

noncomputable def classMatching (i : Fin 5) : MatchingWeights (C.GoodClass i) :=
  uniformMatching (C.classBlue i) (C.classBlue_symm i)

/-- Its average row slack, weighted by the class mass. This formula
also gives zero for an empty good class. -/
noncomputable def alpha (i : Fin 5) : ℝ :=
  (∑ u, (1-(C.classMatching i).load u)) / Fintype.card V

theorem alpha_nonneg (i : Fin 5) : 0 ≤ C.alpha i :=
  div_nonneg (Finset.sum_nonneg fun u _ => (C.classMatching i).slack_nonneg u) (Nat.cast_nonneg _)

theorem sum_goodClass (i : Fin 5) (f : V → ℝ) :
    (∑ u : C.GoodClass i, f u.val) =
      ∑ v : V, if C.label v = i ∧ good G.low C.root C.label v then f v else 0 := by
  let p (v : V) := C.label v = i ∧ good G.low C.root C.label v
  calc
    (∑ u : C.GoodClass i, f u.val) = ∑ v ∈ Finset.univ.filter p, f v :=
      (Finset.sum_subtype _ (by simp [p]) f).symm
    _ = _ := Finset.sum_filter _ _

theorem mass_eq_card (i : Fin 5) :
    C.mass i = (Fintype.card (C.GoodClass i) : ℝ) / Fintype.card V := by
  have hs : (∑ _u : C.GoodClass i, (1:ℝ)) =
      ∑ v : V, flag (C.label v = i ∧ good G.low C.root C.label v) := by
    exact C.sum_goodClass i (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  rw [hs]
  rfl

theorem alpha_le_mass (i : Fin 5) : C.alpha i ≤ C.mass i := by
  rw [C.mass_eq_card i, alpha]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    (∑ u, (1-(C.classMatching i).load u)) ≤ ∑ _u : C.GoodClass i, (1:ℝ) :=
      Finset.sum_le_sum fun u _ => sub_le_self _ ((C.classMatching i).load_nonneg u)
    _ = _ := by simp

noncomputable def classPair (f : V → V → ℝ) (i j : Fin 5) : ℝ :=
  (∑ u : C.GoodClass i, ∑ v : C.GoodClass j, f u.val v.val) / (Fintype.card V : ℝ)^2

noncomputable def redCharge (G : FiniteCover V) (u v : V) : ℝ :=
  G.highRed u v + flag (u = v)

omit [Fintype V] in
theorem redCharge_nonneg (u v : V) : 0 ≤ redCharge G u v :=
  add_nonneg (flag_nonneg _) (flag_nonneg _)

omit [Fintype V] in
theorem redCharge_symm (u v : V) : redCharge G u v = redCharge G v u := by
  unfold redCharge FiniteCover.highRed
  rw [G.color_symm u v, G.weight_symm u v]
  by_cases hu : u = v
  · subst v
    rfl
  · have hv : v ≠ u := Ne.symm hu
    simp [flag, hu, hv]

omit [Fintype V] in
theorem blueSupport_symm (q : ℝ) (u v : V) : G.blueSupport q u v = G.blueSupport q v u := by
  unfold FiniteCover.blueSupport
  rw [G.color_symm u v, G.weight_symm u v]
  by_cases hu : u = v
  · subst v
    rfl
  · have hv : v ≠ u := Ne.symm hu
    simp [hu, hv]

omit [Fintype V] in
theorem blueSupport_nonneg {q : ℝ} (hq : q < 1) (u v : V) : 0 ≤ G.blueSupport q u v := by
  unfold FiniteCover.blueSupport
  split
  · exact le_min (div_nonneg (G.weight_nonneg u v) (sub_nonneg.mpr hq.le)) zero_le_one
  · exact le_rfl

private theorem internal_red_pattern (i : Fin 5) (u v : C.GoodClass i) :
    redCharge G u.val v.val = if C.classBlue i u v then 0 else 1 := by
  by_cases hd : u.val = v.val
  · simp [classBlue, redCharge, FiniteCover.highRed, flag, hd]
  have hlow := C.sameClass_not_low u.property.2 v.property.2
    (u.property.1.trans v.property.1.symm)
  have hhigh := G.high_of_ne_not_low hd hlow
  have hh : (3 : ℝ)⁻¹ ≤ G.weight u.val v.val := by simpa only [one_div] using hhigh
  cases hc : G.color u.val v.val
  · simp [classBlue, redCharge, FiniteCover.highRed, flag, hd, hc, hh]
  · simp [classBlue, redCharge, FiniteCover.highRed, flag, hd, hc]

theorem internal_red_mass (i : Fin 5) :
    C.classPair (redCharge G) i i = C.mass i * C.alpha i := by
  have hrow (u : C.GoodClass i) : (∑ v : C.GoodClass i, redCharge G u.val v.val) =
      (Fintype.card (C.GoodClass i) : ℝ) * (1-(C.classMatching i).load u) := by
    haveI : Nonempty (C.GoodClass i) := ⟨u⟩
    have hc : (Fintype.card (C.GoodClass i) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos (α := C.GoodClass i)))
    have hpoint (v : C.GoodClass i) :
        redCharge G u.val v.val =
          1-(Fintype.card (C.GoodClass i) : ℝ)*(C.classMatching i).weight u v := by
      rw [C.internal_red_pattern i u v]
      cases h : C.classBlue i u v <;> simp [classMatching, uniformMatching, h, hc]
    simp only [hpoint, MatchingWeights.load, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, Finset.mul_sum, mul_sub]
  unfold classPair alpha
  simp only [hrow, ← Finset.mul_sum, C.mass_eq_card i]
  ring

theorem internal_support_add_red (i : Fin 5) {q : ℝ} (hq₀ : 9/10 ≤ q) (hq₁ : q < 1) :
    C.classPair (G.blueSupport q) i i + C.classPair (redCharge G) i i = C.mass i ^ 2 := by
  have hpoint (u v : C.GoodClass i) : G.blueSupport q u.val v.val + redCharge G u.val v.val = 1 := by
    rw [C.internal_red_pattern i u v]
    by_cases hd : u.val = v.val
    · simp [FiniteCover.blueSupport, classBlue, hd]
    cases hc : G.color u.val v.val
    · simp [FiniteCover.blueSupport, classBlue, hd, hc]
    · have hlow := C.sameClass_not_low u.property.2 v.property.2
        (u.property.1.trans v.property.1.symm)
      have hhigh := G.high_of_ne_not_low hd hlow
      have hclip : clipped (1-q) (G.weight u.val v.val) = 1 := by
        apply min_eq_right
        apply (le_div_iff₀ (sub_pos.mpr hq₁)).mpr
        linarith only [hhigh, hq₀]
      simp [FiniteCover.blueSupport, classBlue, hd, hc, hclip]
  simp only [classPair, ← add_div, ← Finset.sum_add_distrib, hpoint, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, C.mass_eq_card i]
  ring

private theorem distinct_of_different_class {i j : Fin 5} (hne : i ≠ j)
    (u : C.GoodClass i) (v : C.GoodClass j) : u.val ≠ v.val := by
  intro h
  exact hne (u.property.1.symm.trans ((congrArg C.label h).trans v.property.1))

/-- Counts a blue-template class pair using two copies of its ordered
weight data. Every wrong-color edge in this pair uses the red budget. -/
theorem adjacent_support_add_red {i j : Fin 5}
    (hne : i ≠ j) (hblue : Pentagon.red i j = true) {q : ℝ} (hq : q < 1)
    (hcap : ∀ u v, u ≠ v → G.color u v = true → G.weight u v ≤ q) :
    C.mass i * C.mass j - C.alpha i * C.alpha j ≤
      2*C.classPair (G.blueSupport q) i j + 2*C.classPair (redCharge G) i j := by
  have hA (u u' : C.GoodClass i) (v : C.GoodClass j)
      (hu : C.classBlue i u u' = true) (hv : G.color u.val v.val = true)
      (hv' : G.color u'.val v.val = true) :
      1-q ≤ G.weight u.val v.val + G.weight u'.val v.val := by
    have hinner : u.val ≠ u'.val ∧ G.color u.val u'.val = true := of_decide_eq_true hu
    have htri := G.triangle hinner.1 (C.distinct_of_different_class hne u v)
      (C.distinct_of_different_class hne u' v)
      (hinner.2.trans hv.symm) (hinner.2.trans hv'.symm)
    linarith only [htri, hcap u.val u'.val hinner.1 hinner.2]
  have hB (u : C.GoodClass i) (v v' : C.GoodClass j)
      (hv : C.classBlue j v v' = true) (h₁ : G.color u.val v.val = true)
      (h₂ : G.color u.val v'.val = true) :
      1-q ≤ G.weight u.val v.val + G.weight u.val v'.val := by
    have hinner : v.val ≠ v'.val ∧ G.color v.val v'.val = true := of_decide_eq_true hv
    have htri := G.triangle (C.distinct_of_different_class hne u v)
      (C.distinct_of_different_class hne u v') hinner.1
      (h₁.trans h₂.symm) (h₁.trans hinner.2.symm)
    linarith only [htri, hcap v.val v'.val hinner.1 hinner.2]
  have hSum := blueCrossSupport (C.classBlue i) (C.classBlue j)
    (C.classBlue_symm i) (C.classBlue_symm j)
    (fun u v => G.color u.val v.val) (fun u v => G.weight u.val v.val)
    (sub_pos.mpr hq) (fun u v => G.weight_nonneg u.val v.val) hA hB
  have hsupport (u : C.GoodClass i) (v : C.GoodClass j) :
      (if G.color u.val v.val then clipped (1-q) (G.weight u.val v.val) else 0) =
      G.blueSupport q u.val v.val := by
    simp [FiniteCover.blueSupport, C.distinct_of_different_class hne u v]
  have hred (u : C.GoodClass i) (v : C.GoodClass j) :
      (if G.color u.val v.val then (0:ℝ) else 1) = redCharge G u.val v.val := by
    have hd := C.distinct_of_different_class hne u v
    cases hc : G.color u.val v.val
    · have hne' : C.label u.val ≠ C.label v.val :=
        fun he => hne (u.property.1.symm.trans (he.trans v.property.1))
      have hw : G.color u.val v.val ≠ Pentagon.red (C.label u.val) (C.label v.val) := by
        rw [u.property.1, v.property.1, hblue, hc]
        decide
      have hhigh := G.high_of_ne_not_low hd (C.wrongCross_not_low u.property.2 v.property.2 hne' hw)
      have hh : (3 : ℝ)⁻¹ ≤ G.weight u.val v.val := by simpa only [one_div] using hhigh
      simp [redCharge, FiniteCover.highRed, flag, hd, hc, hh]
    · simp [redCharge, FiniteCover.highRed, flag, hd, hc]
  simp only [hsupport, hred] at hSum
  change ((Fintype.card (C.GoodClass i) : ℝ)*(Fintype.card (C.GoodClass j) : ℝ) -
      (∑ u, (1-(C.classMatching i).load u)) *
        (∑ v, (1-(C.classMatching j).load v))) / 2 -
      (∑ u : C.GoodClass i, ∑ v : C.GoodClass j, redCharge G u.val v.val) ≤
      ∑ u : C.GoodClass i, ∑ v : C.GoodClass j, G.blueSupport q u.val v.val at hSum
  simp only [C.mass_eq_card i, C.mass_eq_card j, alpha, classPair]
  have hdiv := div_le_div_of_nonneg_right hSum (sq_nonneg (Fintype.card V : ℝ))
  simp only [sub_div] at hdiv
  have hden (x y : ℝ) : x / (Fintype.card V : ℝ) * (y / (Fintype.card V : ℝ)) =
      x*y/(Fintype.card V : ℝ)^2 := by rw [div_mul_div_comm, pow_two]
  rw [hden, hden]
  have half (x : ℝ) : x/2/(Fintype.card V : ℝ)^2 = (x/(Fintype.card V : ℝ)^2)/2 := by
    rw [div_div, div_div, mul_comm (2:ℝ)]
  simp_rw [half] at hdiv
  linarith only [hdiv]

#print axioms internal_red_mass
#print axioms internal_support_add_red
#print axioms adjacent_support_add_red

end Jacobson.EffectiveSupport.FiniteCover.FiveClasses

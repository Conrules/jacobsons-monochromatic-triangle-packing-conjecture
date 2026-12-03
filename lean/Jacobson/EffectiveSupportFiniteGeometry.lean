import Jacobson.EffectiveSupportClassPairs

open scoped BigOperators

namespace Jacobson.EffectiveSupport.FiniteCover.FiveClasses

variable {V : Type*} [Fintype V] [DecidableEq V] {G : FiniteCover V}
variable (C : G.FiveClasses)

omit [DecidableEq V] in
private theorem pairAverage_eq_sum (f : V → V → ℝ) :
    pairAverage f = (∑ u, ∑ v, f u v)/(Fintype.card V : ℝ)^2 := by
  unfold pairAverage average
  rw [pow_two, ← div_div]
  congr 1
  simp only [div_eq_mul_inv, Finset.sum_mul]

omit [DecidableEq V] in
private theorem pairAverage_sum {I : Type*} [Fintype I] (f : I → V → V → ℝ) :
    pairAverage (fun u v => ∑ i, f i u v) = ∑ i, pairAverage (f i) := by
  unfold pairAverage
  simp only [average_sum]

private theorem classPair_eq_filtered (f : V → V → ℝ) (i j : Fin 5) :
    C.classPair f i j = pairAverage (fun u v =>
      if (C.label u = i ∧ good G.low C.root C.label u) ∧
        (C.label v = j ∧ good G.low C.root C.label v) then f u v else 0) := by
  unfold classPair
  rw [pairAverage_eq_sum]
  congr 1
  simp only [C.sum_goodClass j (f _)]
  rw [C.sum_goodClass i (fun u => ∑ v, if C.label v = j ∧ good G.low C.root C.label v then f u v else 0)]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : C.label u = i ∧ good G.low C.root C.label u <;> simp [h]

private theorem classPair_symm (f : V → V → ℝ) (hf : ∀ u v, f u v = f v u) (i j : Fin 5) :
    C.classPair f i j = C.classPair f j i := by
  unfold classPair
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  exact hf _ _

private theorem classPair_nonneg (f : V → V → ℝ) (hf : ∀ u v, 0 ≤ f u v) (i j : Fin 5) :
    0 ≤ C.classPair f i j :=
  div_nonneg (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hf u.val v.val)
    (sq_nonneg _)

private def cycleSum (f : Fin 5 → Fin 5 → ℝ) : ℝ :=
  f 0 1 + f 1 2 + f 2 3 + f 3 4 + f 4 0

private theorem cycleSum_nonneg (f : Fin 5 → Fin 5 → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    0 ≤ cycleSum f := by
  unfold cycleSum
  linarith only [hf 0 1, hf 1 2, hf 2 3, hf 3 4, hf 4 0]

private theorem sum_five (f : Fin 5 → ℝ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Fin.sum_univ_succ, add_assoc]

private theorem selectedSum (f : Fin 5 → Fin 5 → ℝ) (hf : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, if i = j ∨ Pentagon.red i j = true then f i j else 0) =
      (∑ i, f i i) + 2*cycleSum f := by
  simp only [cycleSum, sum_five]
  norm_num [Pentagon.red, Fin.ext_iff]
  rw [hf 0 4, hf 1 0, hf 2 1, hf 3 2, hf 4 3]
  ring

private theorem selectedClassPairs_le (f : V → V → ℝ)
    (hf₀ : ∀ u v, 0 ≤ f u v) (hfSymm : ∀ u v, f u v = f v u) :
    (∑ i, C.classPair f i i) + 2*cycleSum (C.classPair f) ≤ pairAverage f := by
  rw [← selectedSum _ (C.classPair_symm f hfSymm)]
  have hsubset : (∑ i, ∑ j, if i = j ∨ Pentagon.red i j = true then C.classPair f i j else 0) ≤
      ∑ i, ∑ j, C.classPair f i j := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    split
    · exact le_rfl
    · exact C.classPair_nonneg f hf₀ i j
  apply hsubset.trans
  simp only [C.classPair_eq_filtered]
  simp_rw [← pairAverage_sum]
  apply pairAverage_mono
  intro u v
  by_cases hu : good G.low C.root C.label u
  · by_cases hv : good G.low C.root C.label v
    · have hh (i : Fin 5) : (∑ j : Fin 5, if C.label u = i ∧ C.label v = j then f u v else 0) =
          (if C.label u = i then f u v else 0) := by
        by_cases h : C.label u = i <;> simp [h]
      simp [hu, hv, hh]
    · simpa only [hv, and_false, if_false, Finset.sum_const_zero] using hf₀ u v
  · simpa only [hu, and_false, false_and, if_false, Finset.sum_const_zero] using hf₀ u v

theorem class_red_budget [Nonempty V] :
    (∑ i, C.mass i * C.alpha i) ≤ G.highRedDensity+loopDensity V := by
  have h := C.selectedClassPairs_le (redCharge G) redCharge_nonneg redCharge_symm
  have hp : pairAverage (redCharge G) = G.highRedDensity+loopDensity V := by
    unfold redCharge FiniteCover.highRedDensity
    rw [pairAverage_add, pairAverage_diag]
  have hcy := cycleSum_nonneg (C.classPair (redCharge G))
    (C.classPair_nonneg _ redCharge_nonneg)
  rw [hp] at h
  simp only [C.internal_red_mass] at h
  linarith only [h,hcy]

theorem summed_support_bound [Nonempty V] {q : ℝ} (hq₀ : 9/10 ≤ q) (hq₁ : q < 1)
    (hcap : ∀ u v, u ≠ v → G.color u v = true → G.weight u v ≤ q) :
    squares C.mass + cycleProducts C.mass - (G.highRedDensity+loopDensity V) -
      cycleProducts C.alpha ≤ G.supportDensity q := by
  have hR := C.selectedClassPairs_le (redCharge G) redCharge_nonneg redCharge_symm
  have hp : pairAverage (redCharge G) = G.highRedDensity+loopDensity V := by
    unfold redCharge FiniteCover.highRedDensity
    rw [pairAverage_add, pairAverage_diag]
  rw [hp] at hR
  have hS := C.selectedClassPairs_le (G.blueSupport q) (blueSupport_nonneg hq₁) (blueSupport_symm q)
  change _ ≤ G.supportDensity q at hS
  have hInner : (∑ i, C.classPair (G.blueSupport q) i i) + (∑ i, C.classPair (redCharge G) i i) =
      squares C.mass := by
    rw [← Finset.sum_add_distrib]
    simp only [C.internal_support_add_red _ hq₀ hq₁, squares]
  have h01 := C.adjacent_support_add_red (i := 0) (j := 1) (by decide) (by decide) hq₁ hcap
  have h12 := C.adjacent_support_add_red (i := 1) (j := 2) (by decide) (by decide) hq₁ hcap
  have h23 := C.adjacent_support_add_red (i := 2) (j := 3) (by decide) (by decide) hq₁ hcap
  have h34 := C.adjacent_support_add_red (i := 3) (j := 4) (by decide) (by decide) hq₁ hcap
  have h40 := C.adjacent_support_add_red (i := 4) (j := 0) (by decide) (by decide) hq₁ hcap
  unfold cycleSum at hR hS
  unfold cycleProducts
  linarith only [hR,hS,hInner,h01,h12,h23,h34,h40]

noncomputable def redResidual : ℝ := total C.alpha

theorem residual_bounds [Nonempty V] : 0 ≤ C.redResidual ∧ C.redResidual ≤ 1 := by
  unfold redResidual total
  refine ⟨Finset.sum_nonneg fun i _ => C.alpha_nonneg i, ?_⟩
  exact (Finset.sum_le_sum fun i _ => (C.alpha_le_mass i).trans
    (goodMass_le_classMass G.low C.root C.label i)).trans_eq (classMass_sum C.label)

/-- The scalar geometric constraints hold in each finite sample with
the exact diagonal correction in the red-edge budget. -/
theorem supportGeometry [Nonempty V] {q : ℝ} (hq₀ : 9/10 ≤ q) (hq₁ : q < 1)
    (hcap : ∀ u v, u ≠ v → G.color u v = true → G.weight u v ≤ q) :
    Geometry C.imbalance C.bad (G.highRedDensity+loopDensity V) C.redResidual (G.supportDensity q) :=
  geometry_of_five_classes (classMass C.label) C.mass C.alpha
    (classMass_sum C.label) (goodMass_sum G.low C.root C.label)
    (goodMass_nonneg G.low C.root C.label) (goodMass_le_classMass G.low C.root C.label)
    C.alpha_nonneg C.alpha_le_mass rfl rfl C.class_red_budget
    (C.summed_support_bound hq₀ hq₁ hcap)

#print axioms class_red_budget
#print axioms summed_support_bound
#print axioms supportGeometry

end Jacobson.EffectiveSupport.FiniteCover.FiveClasses

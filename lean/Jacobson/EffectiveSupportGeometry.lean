import Jacobson.EffectiveSupportBudget
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

namespace Jacobson.EffectiveSupport

noncomputable def total (x : Fin 5 → ℝ) : ℝ := ∑ i, x i

def squares (x : Fin 5 → ℝ) : ℝ := ∑ i, x i ^ 2

noncomputable def cycleProducts (x : Fin 5 → ℝ) : ℝ :=
  x 0*x 1 + x 1*x 2 + x 2*x 3 + x 3*x 4 + x 4*x 0

noncomputable def centered (x : Fin 5 → ℝ) (i : Fin 5) : ℝ := x i-total x/5

private theorem sum_five (x : Fin 5 → ℝ) :
    (∑ i, x i) = x 0+x 1+x 2+x 3+x 4 := by
  simp [Fin.sum_univ_succ, add_assoc]

private theorem squares_nonneg (x : Fin 5 → ℝ) : 0 ≤ squares x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem centered_squares (x : Fin 5 → ℝ) :
    squares (centered x) = squares x-(total x)^2/5 := by
  simp only [squares, centered, total, sum_five]
  ring

theorem centered_sum (x : Fin 5 → ℝ) : total (centered x) = 0 := by
  simp only [centered, total, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- With total class mass one, each class is close to one fifth in the
particular one-sided sense needed for the greedy estimate. -/
theorem each_class_lower (a : Fin 5 → ℝ) (ha : total a = 1) (i : Fin 5) :
    1/5 - √(4/5*squares (centered a)) ≤ a i := by
  let vec : Fin 5 → ℝ := fun j => if j = i then 1 else 0
  have hvec : total vec = 1 := by simp [vec, total]
  have hvecSq : squares vec = 1 := by
    simp [squares, vec, ite_pow]
  have hvecCentSq : squares (centered vec) = 4/5 := by
    rw [centered_squares, hvec, hvecSq]
    norm_num
  have heq : (∑ j, (-centered a j) * centered vec j) = 1/5 - a i := by
    simp only [centered, ha, hvec]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hsum : (∑ j, a j) = 1 := ha
    simp [vec, mul_ite, neg_sub, hsum]
  have hneg : squares (fun j => -centered a j) = squares (centered a) := by
    simp only [squares, neg_sq]
  have hc := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => -centered a j) (centered vec)
  change (∑ j, (-centered a j) * centered vec j) ≤
    √(squares (fun j => -centered a j))*√(squares (centered vec)) at hc
  rw [heq, hneg, hvecCentSq, mul_comm, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4/5)] at hc
  linarith only [hc]

/-- The degree and missed-neighbor budgets of the greedy partition imply
the two scalar bounds used in the final comparison. -/
theorem greedy_of_five_classes (a x : Fin 5 → ℝ) {T b HR HB : ℝ}
    (hT : T = squares (centered a)) (ha : total a = 1)
    (ha₀ : ∀ i, 0 ≤ a i) (hax : ∀ i, a i ≤ x i) (hb : 0 ≤ b)
    (hMiss : b ≤ total x-1) (hSum : ∑ i, a i*x i ≤ HR+HB) :
    GreedyBounds T b HR HB := by
  have hbase : squares a = T + 1/5 := by
    rw [hT, centered_squares, ha]
    ring
  have hsumNonneg : 0 ≤ ∑ i, a i*(x i-a i) := by
    exact Finset.sum_nonneg fun i _ => mul_nonneg (ha₀ i) (sub_nonneg.mpr (hax i))
  have hExpand : (∑ i, a i*(x i-a i)) = (∑ i, a i*x i)-squares a := by
    simp only [mul_sub, Finset.sum_sub_distrib, squares, pow_two]
  have hTbound : T ≤ HR+HB-1/5 := by linarith only [hsumNonneg, hExpand, hbase, hSum]
  refine ⟨hTbound, ?_⟩
  let L : ℝ := 1/5-√(4/5*T)
  change b*L ≤ HR+HB-1/5-T
  by_cases hL : 0 ≤ L
  · have hClass (i : Fin 5) : L ≤ a i := by
      dsimp [L]
      rw [hT]
      exact each_class_lower a ha i
    have hp : (∑ i, L*(x i-a i)) ≤ ∑ i, a i*(x i-a i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hClass i) (sub_nonneg.mpr (hax i))
    have hSum' : (∑ i, L*(x i-a i)) = L*(total x-1) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [show (∑ i, a i) = 1 from ha]
      rfl
    have hbL := mul_le_mul_of_nonneg_left hMiss hL
    nlinarith only [hExpand, hSum', hbase, hSum, hbL, hp]
  · have hneg := mul_nonpos_of_nonneg_of_nonpos hb (le_of_not_ge hL)
    linarith only [hTbound, hneg]

private theorem triangle_sqrt_squares (x y : Fin 5 → ℝ) :
    √(squares (fun i => x i + y i)) ≤ √(squares x) + √(squares y) := by
  have hc : (∑ i, x i * y i) ≤ √(squares x)*√(squares y) :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y
  have heq : squares (fun i => x i+y i) =
      squares x+squares y+2*(∑ i, x i*y i) := by
    simp only [squares, sum_five]
    ring
  apply (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
  nlinarith only [heq, hc, Real.sq_sqrt (squares_nonneg x), Real.sq_sqrt (squares_nonneg y)]

private theorem squares_le_total_sq (x : Fin 5 → ℝ) (h : ∀ i, 0 ≤ x i) :
    squares x ≤ (total x)^2 := by
  have hx (i : Fin 5) : x i ≤ total x :=
    Finset.single_le_sum (f := x) (fun j _ => h j) (Finset.mem_univ i)
  calc
    squares x ≤ ∑ i, x i*total x :=
      Finset.sum_le_sum fun i _ => by
        simpa only [pow_two] using (mul_le_mul_of_nonneg_left (hx i) (h i))
    _ = (total x)^2 := by rw [← Finset.sum_mul, pow_two]; rfl

/-- The five-cycle case of the weighted triangle-free graph inequality. -/
theorem cycleProducts_le (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    cycleProducts x ≤ (total x)^2/4 := by
  unfold cycleProducts total
  rw [sum_five]
  by_cases h : x 4 ≤ x 0
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h) (hx 3),
      mul_nonneg (hx 2) (hx 4), sq_nonneg (x 0 + x 2 - (x 1 + x 3 + x 4))]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (hx 1),
      mul_nonneg (hx 2) (hx 0), sq_nonneg (x 2 + x 4 - (x 1 + x 3 + x 0))]

theorem squares_add_cycleProducts (x : Fin 5 → ℝ) :
    2/5*(total x)^2 ≤ squares x + cycleProducts x := by
  unfold total squares cycleProducts
  rw [sum_five, sum_five]
  nlinarith only [sq_nonneg (x 0+x 1-(2/5)*(x 0+x 1+x 2+x 3+x 4)),
    sq_nonneg (x 1+x 2-(2/5)*(x 0+x 1+x 2+x 3+x 4)),
    sq_nonneg (x 2+x 3-(2/5)*(x 0+x 1+x 2+x 3+x 4)),
    sq_nonneg (x 3+x 4-(2/5)*(x 0+x 1+x 2+x 3+x 4)),
    sq_nonneg (x 4+x 0-(2/5)*(x 0+x 1+x 2+x 3+x 4))]

/-- Extract the scalar geometric comparisons from the sizes of the five
partition classes and their red inner mass. The final premise is the bound
obtained by summing the Cartesian matching inequalities. -/
theorem geometry_of_five_classes
    (a g red : Fin 5 → ℝ) {T b R S s : ℝ}
    (ha : total a = 1) (hg : total g = 1-b)
    (hg₀ : ∀ i, 0 ≤ g i) (hga : ∀ i, g i ≤ a i)
    (hr₀ : ∀ i, 0 ≤ red i) (hrg : ∀ i, red i ≤ g i)
    (hT : T = squares (centered a)) (hS : S = total red)
    (hR : ∑ i, g i * red i ≤ R)
    (hcross : squares g + cycleProducts g - R - cycleProducts red ≤ s) :
    Geometry T b R S s := by
  have hT₀ : 0 ≤ T := by rw [hT]; exact squares_nonneg _
  have hb₀ : 0 ≤ b := by
    have hh : total g ≤ total a := Finset.sum_le_sum fun i _ => hga i
    linarith only [hh, ha, hg]
  have hb₁ : b ≤ 1 := by
    have hh : 0 ≤ total g := Finset.sum_nonneg fun i _ => hg₀ i
    linarith only [hh, hg]
  have hR₀ : 0 ≤ R := (Finset.sum_nonneg fun i _ => mul_nonneg (hg₀ i) (hr₀ i)).trans hR
  have hS₀ : 0 ≤ S := by rw [hS]; exact Finset.sum_nonneg fun i _ => hr₀ i
  have hred₂ : squares red ≤ R := by
    apply le_trans _ hR
    exact Finset.sum_le_sum fun i _ => by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right (hrg i) (hr₀ i)
  have hvR : squares (centered red) ≤ R-S^2/5 := by
    rw [centered_squares, hS]
    exact sub_le_sub_right hred₂ _
  have hrad : 0 ≤ R-S^2/5 := (squares_nonneg _).trans hvR
  let missing := fun i => a i-g i
  have hmissing (i : Fin 5) : 0 ≤ missing i := sub_nonneg.mpr (hga i)
  have hmissSum : total missing = b := by
    unfold total missing
    rw [Finset.sum_sub_distrib]
    linarith only [show (∑ i, a i) = 1 from ha, show (∑ i, g i) = 1-b from hg]
  have hmissVar : squares (centered missing) ≤ (4/5)*b^2 := by
    rw [centered_squares, hmissSum]
    have hsq := squares_le_total_sq missing hmissing
    rw [hmissSum] at hsq
    linarith only [hsq]
  have hmissVarRoot : √(squares (centered missing)) ≤ √(4/5)*b := by
    calc
      √(squares (centered missing)) ≤ √((4/5)*b^2) := Real.sqrt_le_sqrt hmissVar
      _ = √(4/5)*b := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4/5), Real.sqrt_sq hb₀]
  have hnegSquares : squares (fun i => -centered missing i) = squares (centered missing) := by
    simp only [squares, neg_sq]
  have hsumCenter : centered g = fun i => centered a i + -centered missing i := by
    funext i
    unfold centered
    rw [hmissSum, ha, hg]
    dsimp [missing]
    ring
  have hgTriangle : √(squares (centered g)) ≤ √T+√(4/5)*b := by
    rw [hsumCenter, hT]
    have hh := triangle_sqrt_squares (centered a) (fun i => -centered missing i)
    rw [hnegSquares] at hh
    exact hh.trans (add_le_add le_rfl hmissVarRoot)
  have hnegG : squares (fun i => -centered g i) = squares (centered g) := by
    simp only [squares, neg_sq]
  have hcov : (∑ i, (-centered g i)*centered red i) ≤
      √(squares (centered g))*√(squares (centered red)) := by
    have hh := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => -centered g i) (centered red)
    change (∑ i, (-centered g i)*centered red i) ≤
      √(squares (fun i => -centered g i))*√(squares (centered red)) at hh
    simpa only [hnegG] using hh
  have hcovId : (∑ i, (-centered g i)*centered red i) =
      total g * total red / 5 - ∑ i, g i*red i := by
    simp only [centered, total, sum_five]
    ring
  have hprod :
      √(squares (centered g))*√(squares (centered red)) ≤
        (√T+√(4/5)*b)*√(R-S^2/5) :=
    mul_le_mul hgTriangle (Real.sqrt_le_sqrt hvR) (Real.sqrt_nonneg _)
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hb₀))
  have hroot : (√T+√(4/5)*b)*√(R-S^2/5) =
      √((√T+√(4/5)*b)^2*(R-S^2/5)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hb₀))]
  have hcauchy : (1-b)/5*S ≤ R+√((√T+√(4/5)*b)^2*(R-S^2/5)) := by
    rw [hcovId, hg, ← hS] at hcov
    linarith only [hcov, hprod, hroot, hR]
  have hsupport : 2/5*(1-b)^2-R-S^2/4 ≤ s := by
    have hG := squares_add_cycleProducts g
    have hA := cycleProducts_le red hr₀
    rw [hg] at hG
    rw [← hS] at hA
    linarith only [hG, hA, hcross]
  exact ⟨hT₀, hb₀, hb₁, hR₀, hS₀, hrad, hcauchy, hsupport⟩

#print axioms geometry_of_five_classes
#print axioms greedy_of_five_classes

end Jacobson.EffectiveSupport

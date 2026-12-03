import Mathlib.Tactic

/-! Five-class mass and covariance estimates used by the C5 bootstrap. -/
namespace Jacobson.Pentagon

open scoped BigOperators

theorem finite_covariance_bound
    {ι : Type*} [Fintype ι] (f u : ι → ℝ) (d : ℝ)
    (hu : ∀ i, |u i| ≤ d) :
    |∑ i, f i*u i| ≤ d * ∑ i, |f i| := by
  calc
    |∑ i, f i*u i| ≤ ∑ i, |f i*u i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, d*|f i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, mul_comm d]
      exact mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)
    _ = d * ∑ i, |f i| := by rw [Finset.mul_sum]

theorem five_class_deviation_from_min
    (a : Fin 5 → ℝ) (b m : ℝ)
    (hsum : ∑ i, a i = 1-b) (hb : 0 ≤ b)
    (hm : m ≤ (1/5 : ℝ)) (ha : ∀ i, m ≤ a i) :
    ∑ i, |a i-1/5| ≤ 2-10*m := by
  have hpoint : ∀ i, |a i-1/5| ≤ (a i-m)+(1/5-m) := by
    intro i
    rw [abs_le]
    constructor <;> linarith [ha i]
  calc
    ∑ i, |a i-1/5| ≤ ∑ i, ((a i-m)+(1/5-m)) :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    _ = (1-b)-5*m+5*(1/5-m) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
      norm_num
      <;> ring
    _ ≤ 2-10*m := by linarith

/-- Each coordinate of a vector is controlled by its L1 norm and total sum. -/
theorem coordinate_from_l1
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (b : ℝ) (hsum : ∑ i, f i = -b) (i : ι) :
    -(∑ j, |f j| + b)/2 ≤ f i ∧
      f i ≤ (∑ j, |f j| - b)/2 := by
  have hrest := Finset.abs_sum_le_sum_abs (s := Finset.univ.erase i) f
  have hf : ∑ j ∈ Finset.univ.erase i, f j = -b-f i := by
    have hs := Finset.sum_erase_add (Finset.univ : Finset ι) f (Finset.mem_univ i)
    linarith
  have ha : ∑ j ∈ Finset.univ.erase i, |f j| = ∑ j, |f j|-|f i| := by
    have hs := Finset.sum_erase_add (Finset.univ : Finset ι) (fun j => |f j|)
      (Finset.mem_univ i)
    linarith
  rw [hf, ha] at hrest
  have hp := (abs_le.mp hrest)
  constructor <;> linarith [le_abs_self (f i), neg_le_abs (f i)]

theorem five_class_min_from_deviation
    (a : Fin 5 → ℝ) (b : ℝ) (hsum : ∑ i, a i = 1-b) (i : Fin 5) :
    (1/5 : ℝ) - ((∑ j, |a j-1/5|)+b)/2 ≤ a i := by
  have hf : ∑ j, (a j-(1/5 : ℝ)) = -b := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsum]
    ring
  have h := (coordinate_from_l1 (fun j => a j-(1/5 : ℝ)) b hf i).1
  linarith

/-- The cancellation of the constant part of the root degree is responsible
for the factor deviation, rather than a uniform first-order error. -/
theorem first_replacement_budget
    (a u : Fin 5 → ℝ) (Q b W d t κ : ℝ)
    (hu : ∀ i, |u i| ≤ d)
    (ht : t ≤ (1/10 : ℝ))
    (hraw : Q + (1-W-5*d)*b ≤
      10*t-1-5*(∑ i, (a i-1/5)*u i)+κ/2) :
    Q + (1-W-5*d)*b ≤ 5*d*(∑ i, |a i-1/5|)+κ/2 := by
  have hcov := finite_covariance_bound (fun i => a i-1/5) u d hu
  have hlow := (abs_le.mp hcov).1
  linarith

/-- On five coordinates, a bounded signed vector of small total sum loses
one full coordinate in its L1 estimate. -/
theorem five_signed_l1
    (x : Fin 5 → ℝ) (B E : ℝ) (hB : 0 ≤ B)
    (hx : ∀ i, |x i| ≤ B) (hmean : |∑ i, x i| ≤ E) :
    ∑ i, |x i| ≤ 4*B+E := by
  classical
  let P := Finset.univ.filter (fun i => 0 ≤ x i)
  let N := Finset.univ.filter (fun i => ¬ 0 ≤ x i)
  have hcards : P.card+N.card = 5 := by
    simpa [P,N] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 5))) (fun i => 0 ≤ x i)
  have hcases : P.card ≤ 2 ∨ N.card ≤ 2 := by omega
  have hsum : (∑ i ∈ P, x i)+(∑ i ∈ N, x i) = ∑ i, x i := by
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have habs : ∑ i, |x i| = (∑ i ∈ P, x i)-(∑ i ∈ N, x i) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin 5)) (fun i => 0 ≤ x i) (fun i => |x i|)]
    have hp : ∑ i ∈ P, |x i| = ∑ i ∈ P, x i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact abs_of_nonneg (Finset.mem_filter.mp hi).2
    have hn : ∑ i ∈ N, |x i| = -(∑ i ∈ N, x i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      exact abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hi).2)
    change (∑ i ∈ P, |x i|)+(∑ i ∈ N, |x i|) = _
    rw [hp,hn]
    ring
  have hmean' := abs_le.mp hmean
  rcases hcases with hp | hn
  · have hsmall : (∑ i ∈ P, x i) ≤ 2*B := by
      calc
        (∑ i ∈ P, x i) ≤ ∑ _i ∈ P, B := Finset.sum_le_sum (fun i _ => (abs_le.mp (hx i)).2)
        _ = (P.card : ℝ)*B := by simp
        _ ≤ 2*B := mul_le_mul_of_nonneg_right (by exact_mod_cast hp) hB
    linarith
  · have hsmall : -(∑ i ∈ N, x i) ≤ 2*B := by
      rw [← Finset.sum_neg_distrib]
      calc
        (∑ i ∈ N, -x i) ≤ ∑ _i ∈ N, B :=
          Finset.sum_le_sum (fun i _ => by linarith [(abs_le.mp (hx i)).1])
        _ = (N.card : ℝ)*B := by simp
        _ ≤ 2*B := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hB
    linarith

/-- Applying the odd-coordinate estimate to the five class mean degrees. -/
theorem five_class_mean_degree_l1
    (a u : Fin 5 → ℝ) (A d b : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hA : ∀ i, a i ≤ A)
    (hd : 0 ≤ d) (hu : ∀ i, |u i| ≤ d)
    (hmean : |∑ i, a i*u i| ≤ b*d) :
    5*(∑ i, a i*|u i|) ≤ 20*A*d+5*b*d := by
  have hA0 : 0 ≤ A := le_trans (ha 0) (hA 0)
  have hx : ∀ i, |a i*u i| ≤ A*d := by
    intro i
    rw [abs_mul, abs_of_nonneg (ha i)]
    exact mul_le_mul (hA i) (hu i) (abs_nonneg _) hA0
  have h := five_signed_l1 (fun i => a i*u i) (A*d) (b*d)
    (mul_nonneg hA0 hd) hx hmean
  simp_rw [abs_mul, abs_of_nonneg (ha _)] at h
  nlinarith

theorem symmetric_laplacian_l1
    {ι : Type*} [Fintype ι]
    (s : ι → ι → ℝ) (f : ι → ℝ) (S : ℝ)
    (hpos : ∀ i j, 0 ≤ s i j) (hsym : ∀ i j, s i j = s j i)
    (hrows : ∀ i, ∑ j, s i j ≤ S) :
    (∑ i, |∑ j, s i j*(f i-f j)|) ≤ 2*S*(∑ i, |f i|) := by
  have hpoint : ∀ i,
      |∑ j, s i j*(f i-f j)| ≤ ∑ j, s i j*(|f i|+|f j|) := by
    intro i
    calc
      |∑ j, s i j*(f i-f j)| ≤ ∑ j, |s i j*(f i-f j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, s i j*(|f i|+|f j|) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (hpos i j)]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (f i) (-f j))
          (hpos i j)
  have hfirst : (∑ i, ∑ j, s i j*|f i|) ≤ S*(∑ i, |f i|) := by
    calc
      (∑ i, ∑ j, s i j*|f i|) = ∑ i, (∑ j, s i j)*|f i| := by
        simp_rw [Finset.sum_mul]
      _ ≤ ∑ i, S*|f i| :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hrows i) (abs_nonneg _))
      _ = S*(∑ i, |f i|) := by rw [Finset.mul_sum]
  have hsecond : (∑ i, ∑ j, s i j*|f j|) ≤ S*(∑ i, |f i|) := by
    have heq : (∑ i, ∑ j, s i j*|f j|) = ∑ i, ∑ j, s i j*|f i| := by
      rw [Finset.sum_comm]
      simp_rw [hsym]
    rw [heq]
    exact hfirst
  calc
    (∑ i, |∑ j, s i j*(f i-f j)|) ≤ ∑ i, ∑ j, s i j*(|f i|+|f j|) :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    _ = (∑ i, ∑ j, s i j*|f i|)+(∑ i, ∑ j, s i j*|f j|) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ 2*S*(∑ i, |f i|) := by linarith

theorem laplacian_absorption
    {ι : Type*} [Fintype ι]
    (s : ι → ι → ℝ) (f rhs : ι → ℝ) (S R : ℝ)
    (hpos : ∀ i j, 0 ≤ s i j) (hsym : ∀ i j, s i j = s j i)
    (hrows : ∀ i, ∑ j, s i j ≤ S)
    (heq : ∀ i, f i-(∑ j, s i j*(f i-f j)) = rhs i)
    (hrhs : ∑ i, |rhs i| ≤ R) :
    (1-2*S)*(∑ i, |f i|) ≤ R := by
  have hL := symmetric_laplacian_l1 s f S hpos hsym hrows
  have hpoint : ∀ i, |f i| ≤ |∑ j, s i j*(f i-f j)|+|rhs i| := by
    intro i
    have hx : f i = (∑ j, s i j*(f i-f j))+rhs i := by linarith [heq i]
    calc
      |f i| = |(∑ j, s i j*(f i-f j))+rhs i| := congrArg abs hx
      _ ≤ |∑ j, s i j*(f i-f j)|+|rhs i| := abs_add_le _ _
  have h : (∑ i, |f i|) ≤ ∑ i, (|∑ j, s i j*(f i-f j)|+|rhs i|) :=
    Finset.sum_le_sum (fun i _ => hpoint i)
  rw [Finset.sum_add_distrib] at h
  nlinarith

end Jacobson.Pentagon

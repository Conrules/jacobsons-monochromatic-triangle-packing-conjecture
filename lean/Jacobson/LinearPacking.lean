import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field

/-! Strong duality for finite packing matrices with unit capacities. -/

namespace Jacobson.LinearPacking

open Set Finset
open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

def load (A : I → J → ℝ) (x : J → ℝ) (i : I) : ℝ :=
  ∑ j, A i j * x j

def total {K : Type*} [Fintype K] (x : K → ℝ) : ℝ := ∑ k, x k

def Feasible (A : I → J → ℝ) (x : J → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ i, load A x i ≤ 1

def DualFeasible (A : I → J → ℝ) (y : I → ℝ) : Prop :=
  (∀ i, 0 ≤ y i) ∧ ∀ j, 1 ≤ ∑ i, A i j * y i

omit [Fintype I] in
private theorem zero_feasible (A : I → J → ℝ) : Feasible A 0 := by
  simp [Feasible, load]

private abbrev Target (I : Type*) := (I → ℝ) × ℝ

private def packingMap (A : I → J → ℝ) : (J → ℝ) →ₗ[ℝ] Target I where
  toFun x := (load A x, total x)
  map_add' x y := by
    refine Prod.ext (funext fun i => ?_) ?_
    · simp [load, mul_add, sum_add_distrib]
    · simp [total, sum_add_distrib]
  map_smul' s x := by
    refine Prod.ext (funext fun i => ?_) ?_
    · simp only [load, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_fst]
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    · simp [total, mul_sum]

omit [Fintype I] in
private theorem strictRegion_convex (p : ℝ) :
    Convex ℝ {v : Target I | (∀ i, v.1 i < 1) ∧ p < v.2} := by
  intro x hx y hy a b ha hb hab
  change (∀ i, x.1 i < 1) ∧ p < x.2 at hx
  change (∀ i, y.1 i < 1) ∧ p < y.2 at hy
  have combo (u v q : ℝ) (hu : u < q) (hv : v < q) : a * u + b * v < q := by
    have heq : a * q + b * q = q := by rw [← add_mul, hab, one_mul]
    rcases ha.eq_or_lt with he | hp
    · have he' : b = 1 := by linarith
      simpa [← he, he'] using hv
    · rw [← heq]
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu hp)
        (mul_le_mul_of_nonneg_left hv.le hb)
  constructor
  · intro i
    exact combo _ _ 1 (hx.1 i) (hy.1 i)
  · have hp : -x.2 < -p := neg_lt_neg hx.2
    have hq : -y.2 < -p := neg_lt_neg hy.2
    change p < a * x.2 + b * y.2
    linarith [combo _ _ _ hp hq]

private theorem strictRegion_open (p : ℝ) :
    IsOpen {v : Target I | (∀ i, v.1 i < 1) ∧ p < v.2} := by
  have h :
      {v : Target I | (∀ i, v.1 i < 1) ∧ p < v.2} =
        (⋂ i, {v : Target I | v.1 i < 1}) ∩ {v : Target I | p < v.2} := by
    ext v
    simp
  rw [h]
  exact (isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply i).comp continuous_fst) continuous_const).inter
      (isOpen_lt continuous_const continuous_snd)

/-- A nonnegative coefficient is necessary for a linear function bounded below on a ray. -/
theorem nonneg_of_bounded_ray (b ℓ : ℝ)
    (h : ∀ r : ℝ, 0 ≤ r → ℓ ≤ r * b) : 0 ≤ b := by
  by_contra! hb
  have hnb : 0 < -b := neg_pos.mpr hb
  have hr := h ((|ℓ| + 1) / -b) (by positivity)
  have hid : (|ℓ| + 1) / -b * b = -(|ℓ| + 1) := by
    field_simp [ne_of_lt hb]
  rw [hid] at hr
  linarith [neg_abs_le ℓ]

private def unitVector {K : Type*} [DecidableEq K] (i : K) (j : K) : ℝ :=
  if j = i then 1 else 0

private theorem linear_form_coords [DecidableEq I] (f : StrongDual ℝ (Target I))
    (v : Target I) :
    f v = (∑ i, f (unitVector i, 0) * v.1 i) + f (0, 1) * v.2 := by
  have hs : (∑ i : I, v.1 i • ((unitVector i, 0) : Target I)) + v.2 • (0, 1) = v := by
    refine Prod.ext (funext fun k => ?_) ?_
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst]
      simp [unitVector, mul_ite]
    · simp [Prod.snd_sum]
  conv_lhs => rw [← hs]
  rw [f.map_add, map_sum]
  simp_rw [f.map_smul, smul_eq_mul]
  simp only [mul_comm]

/-- For any upper bound on feasible packing mass, there is a dual certificate
with cost at most that bound. This is finite-dimensional strong LP duality
in the unit-capacity normalization. -/
theorem exists_dual_of_upper_bound (A : I → J → ℝ) (p : ℝ)
    (hp : ∀ x, Feasible A x → total x ≤ p) :
    ∃ y : I → ℝ, DualFeasible A y ∧ total y ≤ p := by
  classical
  let U : Set (Target I) := {v | (∀ i, v.1 i < 1) ∧ p < v.2}
  let D : Set (J → ℝ) := {x | ∀ j, 0 ≤ x j}
  let K := packingMap A '' D
  have hd : Convex ℝ D := by
    intro x hx y hy a b ha hb _ j
    exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))
  have hdis : Disjoint U K := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨hle, hlt⟩ ⟨x, hx, rfl⟩
    exact hlt.not_ge (hp x ⟨hx, fun i => (hle i).le⟩)
  obtain ⟨f, u, hu, hk⟩ :=
    geometric_hahn_banach_open (strictRegion_convex p) (strictRegion_open p)
      (hd.linear_image (packingMap A)) hdis
  have hu0 : u ≤ 0 := by
    have hmem : (0 : Target I) ∈ K :=
      ⟨0, fun _ => le_rfl, (packingMap A).map_zero⟩
    simpa using hk 0 hmem
  let b := f (0, 1)
  have hb : b < 0 := by
    have hp0 : 0 ≤ p := by simpa [total] using hp 0 (zero_feasible A)
    have hv : ((0, p + 1) : Target I) ∈ U := ⟨fun _ => zero_lt_one, by linarith⟩
    have h := (hu _ hv).trans_le hu0
    have hscale : ((p + 1) : ℝ) • ((0, 1) : Target I) = (0, p + 1) := by simp
    rw [← hscale] at h
    rw [f.map_smul, smul_eq_mul] at h
    exact neg_of_mul_neg_right h (by linarith)
  let a (i : I) := f (unitVector i, 0)
  have ha : ∀ i, 0 ≤ a i := by
    intro i
    apply nonneg_of_bounded_ray (a i) (f (0, p + 1))
    intro r hr
    have hmem : ((0, p + 1) : Target I) - r • (unitVector i, 0) ∈ U := by
      refine ⟨fun k => ?_, ?_⟩
      · change 0 - r * unitVector i k < 1
        by_cases hki : k = i
        · subst k
          simpa [unitVector] using (show -r < 1 by linarith)
        · simp [unitVector, hki]
      · change p < p + 1 - r * 0
        simp
    have h := (hu _ hmem).trans_le hu0
    rw [f.map_sub, f.map_smul, smul_eq_mul] at h
    linarith
  have hcol (j : J) : 0 ≤ (∑ i, a i * A i j) + b := by
    have hvc : packingMap A (unitVector j) = ((fun i => A i j), 1) := by
      refine Prod.ext (funext fun i => ?_) ?_
      · change load A (unitVector j) i = A i j
        simp [load, unitVector, mul_ite]
      · change total (unitVector j) = 1
        simp [total, unitVector]
    have hcone : 0 ≤ f ((fun i => A i j), 1) := by
      apply nonneg_of_bounded_ray _ u
      intro r hr
      have hmem : packingMap A (r • unitVector j) ∈ K := by
        refine ⟨_, fun k => ?_, rfl⟩
        change 0 ≤ r * unitVector j k
        apply mul_nonneg hr
        by_cases hkj : k = j
        · subst k
          simp [unitVector]
        · simp [unitVector, hkj]
      have h := hk _ hmem
      simpa only [(packingMap A).map_smul, hvc, f.map_smul, smul_eq_mul] using h
    rw [linear_form_coords] at hcone
    simpa [a, b] using hcone
  have hlim : f ((1 : I → ℝ), p) ≤ 0 := by
    let v : Target I := (1, p)
    let d : Target I := (-1, 1)
    by_contra! hpos
    change 0 < f v at hpos
    let r := f v / (|f d| + 1)
    have hr : 0 < r := by dsimp [r]; positivity
    have hmem : v + r • d ∈ U := by
      refine ⟨fun i => ?_, ?_⟩
      · change 1 + r * (-1) < 1
        linarith
      · change p < p + r * 1
        linarith
    have h := (hu _ hmem).trans_le hu0
    rw [f.map_add, f.map_smul, smul_eq_mul] at h
    have hrmul : r * (|f d| + 1) = f v := by
      dsimp [r]
      field_simp [ne_of_gt (show 0 < |f d| + 1 by positivity)]
    have hbound := mul_le_mul_of_nonneg_left (neg_abs_le (f d)) hr.le
    nlinarith
  have hsum : (∑ i, a i) + b * p ≤ 0 := by
    rw [linear_form_coords] at hlim
    simpa [a, b] using hlim
  have hden : 0 < -b := neg_pos.mpr hb
  refine ⟨fun i => a i / -b, ⟨fun i => div_nonneg (ha i) hden.le, ?_⟩, ?_⟩
  · intro j
    change 1 ≤ ∑ i, A i j * (a i / -b)
    simp_rw [← mul_div_assoc]
    rw [← sum_div, le_div_iff₀ hden]
    simpa [mul_comm (A _ j)] using (show 1 * -b ≤ ∑ i, a i * A i j by linarith [hcol j])
  · rw [total, ← sum_div, div_le_iff₀ hden]
    linarith

end Jacobson.LinearPacking


namespace Jacobson.LinearPacking

open Set Finset
open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype I] in
private theorem continuous_load (A : I → J → ℝ) (i : I) :
    Continuous (fun x : J → ℝ => load A x i) := by
  unfold load
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

private theorem continuous_total : Continuous (total : (J → ℝ) → ℝ) := by
  unfold total
  exact continuous_finsetSum _ fun j _ => continuous_apply j

omit [Fintype I] in
/-- If every column has a coefficient at least one, all feasible coordinates
are bounded by one and a maximum exists. -/
theorem exists_primal_maximum (A : I → J → ℝ) (hn : ∀ i j, 0 ≤ A i j)
    (hb : ∀ j, ∃ i, 1 ≤ A i j) :
    ∃ x : J → ℝ, Feasible A x ∧ ∀ y, Feasible A y → total y ≤ total x := by
  classical
  let S : Set (J → ℝ) := {x | Feasible A x}
  have hS : S = (⋂ j, {x : J → ℝ | 0 ≤ x j}) ∩ (⋂ i, {x | load A x i ≤ 1}) := by
    ext x
    simp [S, Feasible]
  have hclosed : IsClosed S := by
    rw [hS]
    exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_iInter fun i => isClosed_le (continuous_load A i) continuous_const)
  have hsubset : S ⊆ Set.pi univ (fun _ => Icc (0 : ℝ) 1) := by
    intro x hx j _
    obtain ⟨i, hij⟩ := hb j
    refine ⟨hx.1 j, ?_⟩
    calc
      x j = 1 * x j := (one_mul _).symm
      _ ≤ A i j * x j := mul_le_mul_of_nonneg_right hij (hx.1 j)
      _ ≤ load A x i := single_le_sum (f := fun k => A i k * x k)
        (fun k _ => mul_nonneg (hn i k) (hx.1 k)) (mem_univ j)
      _ ≤ 1 := hx.2 i
  have hcompact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsubset
  obtain ⟨x, hx, hmax⟩ := hcompact.exists_isMaxOn ⟨0, zero_feasible A⟩ continuous_total.continuousOn
  exact ⟨x, hx, fun y hy => hmax hy⟩

end Jacobson.LinearPacking




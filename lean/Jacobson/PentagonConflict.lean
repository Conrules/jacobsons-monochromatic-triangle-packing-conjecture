import Mathlib.Tactic

/-! The C5 root conflict graph is a bipartite K₅,₅ minus a matching.
The finite rational orientation below proves the sharp conflict charge
without relying on a floating-point calculation or an external program. -/
namespace Jacobson.Pentagon

open scoped BigOperators

abbrev ConflictVertex := Fin 5 × Bool

def Conflicts (e f : ConflictVertex) : Prop := e.1 ≠ f.1 ∧ e.2 ≠ f.2

instance (e f : ConflictVertex) : Decidable (Conflicts e f) :=
  inferInstanceAs (Decidable (e.1 ≠ f.1 ∧ e.2 ≠ f.2))

def conflictEndpoints (e : ConflictVertex) : Fin 5 × Fin 5 :=
  if e.2 then (e.1,e.1+1) else (e.1+2,e.1+4)

def sharesEndpoint (e f : ConflictVertex) : Prop :=
  (conflictEndpoints e).1 = (conflictEndpoints f).1 ∨
  (conflictEndpoints e).1 = (conflictEndpoints f).2 ∨
  (conflictEndpoints e).2 = (conflictEndpoints f).1 ∨
  (conflictEndpoints e).2 = (conflictEndpoints f).2

instance (e f : ConflictVertex) : Decidable (sharesEndpoint e f) := by
  unfold sharesEndpoint
  infer_instance

theorem endpoints_distinct :
    ∀ e : ConflictVertex, (conflictEndpoints e).1 ≠ (conflictEndpoints e).2 := by decide

theorem all_pentagon_edges :
    ∀ i j : Fin 5, i ≠ j → ∃ e : ConflictVertex,
      conflictEndpoints e = (i,j) ∨ conflictEndpoints e = (j,i) := by decide

theorem pentagon_conflict_graph :
    ∀ e f : ConflictVertex, Conflicts e f ↔ e.2 ≠ f.2 ∧ sharesEndpoint e f := by decide

def conflictCharge (a b e f : ConflictVertex) : ℕ :=
  if e = a ∨ e = b then 0
  else if f = a ∨ f = b then 4
  else if a.2 = b.2 then
    if e.2 = a.2 then
      if f.1 = a.1 ∨ f.1 = b.1 then 2 else 3
    else
      if e.1 = a.1 ∨ e.1 = b.1 then 2 else 1
  else 2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem conflict_charge_bounds :
    ∀ a b e f : ConflictVertex, 0 ≤ conflictCharge a b e f ∧
      conflictCharge a b e f ≤ 4 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem conflict_charge_complement :
    ∀ a b e f : ConflictVertex, a ≠ b → ¬ Conflicts a b → Conflicts e f →
      conflictCharge a b e f + conflictCharge a b f e = 4 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem conflict_charge_rows :
    ∀ a b : ConflictVertex, a ≠ b → ¬ Conflicts a b → ∀ e : ConflictVertex,
      (∑ f, if Conflicts e f then conflictCharge a b e f else 0) =
        if e = a ∨ e = b then 0 else (10 : ℕ) := by decide

theorem conflict_charge_inequality
    (z : ConflictVertex → ℝ) (a b : ConflictVertex)
    (hab : a ≠ b) (hallow : ¬ Conflicts a b)
    (hz : ∀ e, 0 ≤ z e) (hz1 : ∀ e, z e ≤ 1) :
    (∑ e, ∑ f, if Conflicts e f then z e*z f else 0) ≤
      5*(∑ e, if e = a ∨ e = b then 0 else z e) := by
  let c : ConflictVertex → ConflictVertex → ℝ :=
    fun e f => (if Conflicts e f then (conflictCharge a b e f : ℝ) else 0) / 4
  have hsym : ∀ e f, Conflicts e f ↔ Conflicts f e := by
    intro e f
    simp only [Conflicts, ne_comm]
  have hpoint : ∀ e f, (if Conflicts e f then z e*z f else 0) ≤
      c e f*z e+c f e*z f := by
    intro e f
    by_cases h : Conflicts e f
    · have hc := conflict_charge_bounds a b e f
      have hc' := conflict_charge_bounds a b f e
      have he : (0 : ℝ) ≤ (conflictCharge a b e f : ℝ)/4 := by positivity
      have hf : (0 : ℝ) ≤ (conflictCharge a b f e : ℝ)/4 := by positivity
      have htc : (conflictCharge a b e f : ℝ)+(conflictCharge a b f e : ℝ) = 4 := by
        exact_mod_cast conflict_charge_complement a b e f hab hallow h
      have ht : (conflictCharge a b e f : ℝ)/4+
          (conflictCharge a b f e : ℝ)/4 = 1 := by linarith
      have hze : z e*z f ≤ z e := by nlinarith [hz e, hz f, hz1 f]
      have hzf : z e*z f ≤ z f := by nlinarith [hz e, hz f, hz1 e]
      have hp := mul_le_mul_of_nonneg_left hze he
      have hq := mul_le_mul_of_nonneg_left hzf hf
      have heq : (conflictCharge a b e f : ℝ)/4*(z e*z f)+
          (conflictCharge a b f e : ℝ)/4*(z e*z f) = z e*z f := by
        rw [← add_mul, ht, one_mul]
      simp only [c, if_pos h, if_pos ((hsym e f).mp h)]
      linarith
    · have h' : ¬ Conflicts f e := by exact fun hf => h ((hsym e f).mpr hf)
      simp [c, h, h']
  have hrow : ∀ e, ∑ f, c e f = if e = a ∨ e = b then 0 else (5/2 : ℝ) := by
    intro e
    have h := conflict_charge_rows a b hab hallow e
    have hc : (∑ f, if Conflicts e f then (conflictCharge a b e f : ℝ) else 0) =
        if e = a ∨ e = b then 0 else (10 : ℝ) := by exact_mod_cast h
    dsimp [c]
    rw [← Finset.sum_div, hc]
    split_ifs <;> norm_num
  have hswap : (∑ e, ∑ f, c f e*z f) = ∑ e, ∑ f, c e f*z e := by
    rw [Finset.sum_comm]
  calc
    (∑ e, ∑ f, if Conflicts e f then z e*z f else 0) ≤
        ∑ e, ∑ f, (c e f*z e+c f e*z f) :=
      Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun f _ => hpoint e f))
    _ = 2*(∑ e, (∑ f, c e f)*z e) := by
      simp_rw [Finset.sum_add_distrib]
      rw [hswap]
      simp_rw [Finset.sum_mul]
      ring
    _ = 5*(∑ e, if e = a ∨ e = b then 0 else z e) := by
      simp_rw [hrow]
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> ring

/-- Every allowed pair has weight at most W - (2/5)F. Here the
double conflict sum is 2F, since each unordered pair is counted twice. -/
theorem allowed_pair_weight_bound
    (z : ConflictVertex → ℝ) (a b : ConflictVertex)
    (hab : a ≠ b) (hallow : ¬ Conflicts a b)
    (hz : ∀ e, 0 ≤ z e) (hz1 : ∀ e, z e ≤ 1) :
    z a+z b ≤ (∑ e, z e) -
      (1/5 : ℝ)*(∑ e, ∑ f, if Conflicts e f then z e*z f else 0) := by
  classical
  have hcost := conflict_charge_inequality z a b hab hallow hz hz1
  have hsel : (∑ e, if e = a ∨ e = b then z e else 0) = z a+z b := by
    rw [← Finset.sum_filter]
    have hset : Finset.univ.filter (fun e => e = a ∨ e = b) = {a,b} := by
      ext e
      simp
    rw [hset]
    simp [hab]
  have hsplit : (∑ e, z e) =
      (∑ e, if e = a ∨ e = b then z e else 0) +
      (∑ e, if e = a ∨ e = b then 0 else z e) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring
  rw [hsel] at hsplit
  linarith

end Jacobson.Pentagon

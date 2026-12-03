import Jacobson.ProofReduction
import Jacobson.FiniteModel

/-! Pass from the two covers of a finite complete graph to a uniform i.i.d.
vertex model. The added red diagonal has weight one. The fee formulas keep
both colors on one model and account for the diagonal exactly. -/

namespace Jacobson.FiniteEmbedding

open Finset

variable {V : Type*} [DecidableEq V]

def pair (x y : V) (h : x ≠ y) : Edge V :=
  ⟨{x, y}, card_eq_two.mpr ⟨x, y, h, rfl⟩⟩

theorem pair_symm {x y : V} (h : x ≠ y) : pair x y h = pair y x h.symm :=
  Subtype.ext (pair_comm x y)

def extend {A : Type*} (d : A) (f : Edge V → A) (x y : V) : A :=
  if h : x = y then d else f (pair x y h)

theorem extend_symm {A : Type*} (d : A) (f : Edge V → A) (x y : V) :
    extend d f x y = extend d f y x := by
  by_cases h : x = y
  · subst y
    rfl
  · simp only [extend, dif_neg h, dif_neg (Ne.symm h), pair_symm h]

def triple {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : Triangle V :=
  ⟨{x, y, z}, card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩⟩

theorem three_edges [Fintype V] {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    triangleEdges (triple hxy hxz hyz) =
      {pair x y hxy, pair x z hxz, pair y z hyz} := by
  classical
  ext e
  simp only [mem_triangleEdges, mem_insert, mem_singleton]
  constructor
  · intro hi
    obtain ⟨a, b, hab, he⟩ := card_eq_two.mp e.property
    simp only [Incident, he, triple, insert_subset_iff, singleton_subset_iff, mem_insert,
      mem_singleton] at hi
    obtain ⟨ha, hb⟩ := hi
    rcases ha with h|h|h <;> subst a <;> rcases hb with h|h|h <;> subst b <;>
      simp_all [Subtype.ext_iff, pair, pair_comm]
  · rintro (rfl | rfl | rfl) <;> simp [Incident, pair, triple, insert_subset_iff]

noncomputable def TwoCovers.colorFunction {n : ℕ} (C : Jacobson.TwoCovers n) (c : Color) :
    Edge (Fin n) → ℝ := match c with
  | .red => C.red
  | .blue => C.blue

private theorem colorFunction_cover {n : ℕ} (C : Jacobson.TwoCovers n) (c : Color) :
    IsFractionalCover C.coloring c (TwoCovers.colorFunction C c) := by
  cases c
  · exact C.red_cover
  · exact C.blue_cover

private theorem combined_at {n : ℕ} (C : Jacobson.TwoCovers n) (e : Edge (Fin n)) :
    C.red e + C.blue e = TwoCovers.colorFunction C (C.coloring e) e := by
  cases h : C.coloring e with
  | red => simp [TwoCovers.colorFunction, C.blue_cover.2.1 e (by simp [h])]
  | blue => simp [TwoCovers.colorFunction, C.red_cover.2.1 e (by simp [h])]

private theorem combined_nonneg {n : ℕ} (C : Jacobson.TwoCovers n) (e : Edge (Fin n)) :
    0 ≤ C.red e + C.blue e := add_nonneg (C.red_cover.1 e) (C.blue_cover.1 e)

private theorem combined_le {n : ℕ} (C : Jacobson.TwoCovers n) (e : Edge (Fin n)) :
    C.red e + C.blue e ≤ 1 := by
  rw [combined_at]
  cases C.coloring e with
  | red => exact C.red_capped e
  | blue => exact C.blue_capped e

private theorem extended_cover {n : ℕ} (C : Jacobson.TwoCovers n) (x y z : Fin n) :
    let χ := extend Color.red C.coloring
    let w := extend (1 : ℝ) (fun e => C.red e + C.blue e)
    χ x y = χ x z → χ x y = χ y z → 1 ≤ w x y + w x z + w y z := by
  dsimp only
  have hw (a b : Fin n) : 0 ≤ extend (1 : ℝ) (fun e => C.red e + C.blue e) a b := by
    unfold extend
    split
    · norm_num
    · exact combined_nonneg C _
  by_cases hxy : x = y
  · subst y
    intro _ _
    have hd : extend (1 : ℝ) (fun e => C.red e + C.blue e) x x = 1 := by simp [extend]
    rw [hd]
    linarith [hw x z]
  by_cases hxz : x = z
  · subst z
    intro _ _
    have hd : extend (1 : ℝ) (fun e => C.red e + C.blue e) x x = 1 := by simp [extend]
    rw [hd]
    linarith [hw x y, hw y x]
  by_cases hyz : y = z
  · subst z
    intro _ _
    have hd : extend (1 : ℝ) (fun e => C.red e + C.blue e) y y = 1 := by simp [extend]
    rw [hd]
    linarith [hw x y]
  intro h₁ h₂
  simp only [extend, dif_neg hxy, dif_neg hxz, dif_neg hyz] at h₁ h₂ ⊢
  let c := C.coloring (pair x y hxy)
  have hm : Monochromatic C.coloring c (triple hxy hxz hyz) := by
    intro e he
    have hem := mem_triangleEdges.mpr he
    rw [three_edges] at hem
    simp only [mem_insert, mem_singleton] at hem
    rcases hem with rfl|rfl|rfl
    · rfl
    · exact h₁.symm
    · exact h₂.symm
  have ht := (colorFunction_cover C c).2.2 _ hm
  rw [three_edges] at ht
  have hAB : pair x y hxy ≠ pair x z hxz := by
    intro h
    have hv : y ∈ (pair x z hxz).val := h ▸ (show y ∈ (pair x y hxy).val by simp [pair])
    simp [pair, Ne.symm hxy, hyz] at hv
  have hAC : pair x y hxy ≠ pair y z hyz := by
    intro h
    have hv : x ∈ (pair y z hyz).val := h ▸ (show x ∈ (pair x y hxy).val by simp [pair])
    simp [pair, hxy, hxz] at hv
  have hBC : pair x z hxz ≠ pair y z hyz := by
    intro h
    have hv : x ∈ (pair y z hyz).val := h ▸ (show x ∈ (pair x z hxz).val by simp [pair])
    simp [pair, hxy, hxz] at hv
  simp [hAB, hAC, hBC] at ht
  rw [combined_at C (pair x y hxy), combined_at C (pair x z hxz), combined_at C (pair y z hyz),
    ← h₁, ← h₂]
  dsimp only [c] at ht
  linarith

/-- Every nonempty finite coloring with two feasible capped covers gives a
feasible i.i.d. model on the very same vertex set. -/
noncomputable def ofCovers {n : ℕ} (hn : 0 < n) (C : Jacobson.TwoCovers n) : FiniteModel (Fin n) where
  vertexMass _ := 1 / n
  vertexMass_nonneg _ := by positivity
  vertexMass_total := by simp [Nat.ne_of_gt hn]
  color := extend .red C.coloring
  color_symm := extend_symm _ _
  weight := extend 1 (fun e => C.red e + C.blue e)
  weight_symm := extend_symm _ _
  weight_nonneg x y := by unfold extend; split <;> first | exact zero_le_one | exact combined_nonneg C _
  weight_le_one x y := by unfold extend; split <;> first | exact le_rfl | exact combined_le C _
  covers := extended_cover C

theorem pair_value_iff (x y a b : V) :
    ({x,y} : Finset V) = {a,b} ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simpa only [← Finset.coe_inj, Finset.coe_insert, Finset.coe_singleton] using
    (Set.pair_eq_pair_iff (x := x) (y := y) (z := a) (w := b))

/-- Each undirected edge contributes twice to an ordered pair sum. -/
theorem ordered_sum [Fintype V] (f : Edge V → ℝ) (d : ℝ) :
    (∑ x : V, ∑ y : V, extend d f x y) = 2 * coverMass f + Fintype.card V * d := by
  classical
  let term (e : Edge V) (x y : V) := if ({x,y} : Finset V) = e.val then f e else 0
  have expand (x y : V) : extend d f x y = (∑ e, term e x y) + if x = y then d else 0 := by
    by_cases h : x = y
    · subst y
      have hz (e : Edge V) : term e x x = 0 := by
        have hne : ({x,x} : Finset V) ≠ e.val := by
          intro h'
          have hcard := congrArg Finset.card h'
          simp [e.property] at hcard
        exact if_neg hne
      simp [extend, hz]
    · have hterm (e : Edge V) : term e x y = if e = pair x y h then f e else 0 := by
        have hp : ({x,y} : Finset V) = e.val ↔ e = pair x y h :=
          ⟨fun he => Subtype.ext he.symm, fun he => by rw [he]; rfl⟩
        simp only [term, hp]
      simp [extend, h, hterm]
  have counted (e : Edge V) : (∑ x, ∑ y, term e x y) = 2 * f e := by
    obtain ⟨a, b, hab, he⟩ := card_eq_two.mp e.property
    have hpoint (x y : V) : term e x y =
        (if x = a then (if y = b then f e else 0) else 0) +
        (if x = b then (if y = a then f e else 0) else 0) := by
      simp only [term, he, pair_value_iff]
      by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hya : y = a <;>
        by_cases hyb : y = b <;> simp_all
    simp_rw [hpoint, sum_add_distrib]
    simp [Finset.sum_ite_irrel, two_mul]
  simp_rw [expand, sum_add_distrib]
  rw [show (∑ x : V, ∑ y : V, ∑ e : Edge V, term e x y) =
      ∑ e : Edge V, ∑ x : V, ∑ y : V, term e x y by
        simp_rw [Finset.sum_comm (f := fun y e => term e _ y)]
        exact Finset.sum_comm]
  simp [counted, coverMass, ← Finset.mul_sum]

private theorem ofCovers_colorWeight {n : ℕ} (hn : 0 < n) (C : Jacobson.TwoCovers n)
    (c : Color) (x y : Fin n) :
    (ofCovers hn C).colorWeight c x y =
      extend (if Color.red = c then 1 else 0) (TwoCovers.colorFunction C c) x y := by
  by_cases h : x = y
  · subst y
    simp [FiniteModel.colorWeight, ofCovers, extend]
  · simp only [FiniteModel.colorWeight, ofCovers, extend, dif_neg h]
    rw [combined_at]
    split
    · next hc => rw [hc]
    · next hc => exact ((colorFunction_cover C c).2.1 _ hc).symm

theorem ofCovers_fee {n : ℕ} (hn : 0 < n) (C : Jacobson.TwoCovers n) (c : Color) :
    (ofCovers hn C).fee c =
      (2 * coverMass (TwoCovers.colorFunction C c) +
        n * (if Color.red = c then 1 else 0)) / (n : ℝ)^2 := by
  unfold FiniteModel.fee FiniteModel.rowFee FlagSampling.expect
  simp_rw [ofCovers_colorWeight]
  change (∑ x : Fin n, (1 / (n : ℝ)) * (∑ y : Fin n, 1 / (n : ℝ) * _)) = _
  simp_rw [← Finset.mul_sum]
  rw [ordered_sum]
  simp only [Fintype.card_fin]
  ring

/-- A fixed gap for arbitrarily large graph covers forces both ordered fees
below one tenth in a single finite probability model. -/
theorem cheap_model_of_not_cover_lower (h : ¬ CoverJacobsonLowerBound) :
    ∃ n : ℕ, ∃ M : FiniteModel (Fin n), M.fee .red < 1/10 ∧ M.fee .blue < 1/10 := by
  obtain ⟨ε, hε, he⟩ := not_cover_lower_iff.mp h
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε + 1)
  obtain ⟨n, hn, C, hr, hb⟩ := he N
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : 1 / ε < (n : ℝ) := by linarith
  have hnpos : (0 : ℝ) < n := (by positivity : (0 : ℝ) < 1 / ε).trans hn₁
  have hn' : 0 < n := by exact_mod_cast hnpos
  have hlarge := mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hn₁) hnpos
  refine ⟨n, ofCovers hn' C, ?_, ?_⟩
  · rw [ofCovers_fee, div_lt_iff₀ (sq_pos_of_pos hnpos)]
    simp only [TwoCovers.colorFunction, if_true, mul_one]
    nlinarith only [hr, hlarge, hnpos]
  · rw [ofCovers_fee, div_lt_iff₀ (sq_pos_of_pos hnpos)]
    simp only [TwoCovers.colorFunction, reduceCtorEq, if_false, mul_zero, add_zero]
    nlinarith only [hb, hlarge, hnpos]

end Jacobson.FiniteEmbedding

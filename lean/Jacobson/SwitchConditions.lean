import Jacobson.SwitchOptimization

namespace Jacobson.SwitchOptimization
open Finset FiniteModel
variable {V : Type} [Fintype V]

noncomputable def oldPrice (M : FiniteModel V) (q : ℝ) (x y : V) :=
  q*M.colorWeight .red x y+(1-q)*M.colorWeight .blue x y

noncomputable def altPrice (M : FiniteModel V) (q : ℝ) (x y : V) :=
  q*switched M .red x y+(1-q)*switched M .blue x y

noncomputable def priced (M : FiniteModel V) (q : ℝ) (u : Sym2 V → ℝ) (x y : V) :=
  (1-u s(x,y))*oldPrice M q x y + u s(x,y)*altPrice M q x y

private theorem weighted_form (M : FiniteModel V) (p d : V → ℝ) (u : Sym2 V → ℝ) (q : ℝ) :
    q*form p d (edge M u .red)+(1-q)*form p d (edge M u .blue) = form p d (priced M q u) := by
  unfold form
  simp only [Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  unfold edge priced oldPrice altPrice
  ring

private theorem equality_on_support {I : Type} [Fintype I] {p f g : I → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hfg : ∀ x, f x ≤ g x) (hs : (∑ x, p x*g x) ≤ ∑ x, p x*f x) {x : I} (hx : 0 < p x) :
    f x = g x := by
  have hd (y : I) : 0 ≤ p y*(g y-f y) := mul_nonneg (hp y) (sub_nonneg.mpr (hfg y))
  have hh := single_le_sum (fun y (_ : y ∈ (univ : Finset I)) => hd y) (mem_univ x)
  simp only [mul_sub,sum_sub_distrib] at hh
  exact le_antisymm (hfg x) ((mul_le_mul_iff_right₀ hx).mp (by linarith))

private noncomputable def best (M : FiniteModel V) (q : ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => if oldPrice M q x y ≤ altPrice M q x y then 0 else 1,by
    intro x y
    dsimp only
    unfold oldPrice altPrice switched
    rw [M.colorWeight_symm .red x y,M.colorWeight_symm .blue x y,M.color_symm x y]⟩

private theorem best_box (M : FiniteModel V) (q : ℝ) : best M q ∈ Set.Icc 0 1 := by
  constructor <;> intro e <;> induction e using Sym2.inductionOn with
  | _ x y => unfold best; rw [Sym2.lift_mk]; dsimp only; split <;> norm_num

private theorem best_min (M : FiniteModel V) (q : ℝ) (x y : V) :
    priced M q (best M q) x y = min (oldPrice M q x y) (altPrice M q x y) := by
  simp only [priced,best,Sym2.lift_mk]
  split_ifs with h
  · simp [min_eq_left h]
  · simp [min_eq_right (le_of_not_ge h)]

private theorem min_le_mix {a b u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    min a b ≤ (1-u)*a+u*b := by
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left a b) (sub_nonneg.mpr hu.2)
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right a b) hu.1
  linarith only [h₁,h₂]

def StationaryAndCapped (M : FiniteModel V) (v : State V) (q : ℝ) : Prop :=
  (∀ x, 0 < v.1 x →
    (∑ y, v.1 y * priced M q v.2 x y) = form v.1 v.1 (priced M q v.2)) ∧
  ∀ x y, 0 < v.1 x → 0 < v.1 y →
    (v.2 s(x,y) < 1 → oldPrice M q x y ≤ altPrice M q x y) ∧
    (0 < v.2 s(x,y) → altPrice M q x y ≤ oldPrice M q x y)

/-- Both retained and switched states minimize their price on every
positive-mass pair, with exactly the price that makes all supported rows
constant. In particular a retained blue state has (1-q)w ≤ q. -/
theorem exists_stationary_capped_switch (M : FiniteModel V) {k : ℝ}
    (hr : M.fee .red < k) (hb : M.fee .blue < k) :
    ∃ v ∈ domain V, ∃ q ∈ Set.Ioo (0:ℝ) 1, fee M v .red < k ∧ fee M v .blue < k ∧
      StationaryAndCapped M v q := by
  classical
  obtain ⟨v,hv,q,hq,hr',hb',hrow,hstate⟩ := exists_common_price M hr hb
  let p := v.1
  have hp : p ∈ stdSimplex ℝ V := hv.1
  let w := priced M q v.2
  let z := priced M q (best M q)
  have lower (x y : V) : z x y ≤ w x y := by
    rw [show z x y = _ from best_min M q x y]
    exact min_le_mix ⟨hv.2.1 _,hv.2.2 _⟩
  have rowlow (x : V) : (∑ y,p y*z x y) ≤ ∑ y,p y*w x y :=
    sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (lower x y) (hp.1 y)
  have hsum := hstate (best M q) (best_box M q)
  simp only [fee, weighted_form] at hsum
  refine ⟨v,hv,q,hq,hr',hb',?_,?_⟩
  · let avg := form p p w
    have rowge (x : V) : avg ≤ ∑ y, p y*w x y := by
      let d (y : V) : ℝ := if y=x then 1 else 0
      have hd : d ∈ stdSimplex ℝ V := ⟨by intro y; simp [d]; split <;> norm_num,by simp [d]⟩
      have h := hrow d hd
      simp only [fee,cross,weighted_form] at h
      simpa [form,d,ite_mul,zero_mul,p,w,avg] using h
    have he : (∑ x,p x*(∑ y,p y*w x y)) ≤ ∑ x,p x*avg := by
      rw [← sum_mul,hp.2,one_mul]
      exact le_rfl
    intro x hx
    exact (equality_on_support hp.1 rowge he hx).symm
  · intro x y hx hy
    have roweq := equality_on_support hp.1 rowlow hsum hx
    have pairEq := equality_on_support hp.1 (lower x) roweq.ge hy
    change priced M q (best M q) x y = priced M q v.2 x y at pairEq
    rw [best_min] at pairEq
    unfold priced at pairEq
    generalize oldPrice M q x y = a at *
    generalize altPrice M q x y = b at *
    change min a b = (1-v.2 s(x,y))*a+v.2 s(x,y)*b at pairEq
    constructor
    · intro hu
      by_contra! h
      rw [min_eq_right h.le] at pairEq
      nlinarith only [mul_pos (sub_pos.mpr hu) (sub_pos.mpr h),pairEq]
    · intro hu
      by_contra! h
      rw [min_eq_left h.le] at pairEq
      nlinarith only [mul_pos hu (sub_pos.mpr h),pairEq]

end Jacobson.SwitchOptimization

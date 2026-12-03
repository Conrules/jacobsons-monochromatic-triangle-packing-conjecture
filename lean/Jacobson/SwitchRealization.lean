import Jacobson.BitLaw
import Jacobson.SwitchOptimization
import Mathlib.Analysis.Real.Sqrt

/-! Realize the entire fractional switch matrix as one deterministic finite
decoration. Each vertex is independently marked by a finite vector of bits;
a pair switches precisely when both endpoint bits for that pair are set. -/
namespace Jacobson.SwitchRealization

open Finset FiniteModel SwitchOptimization
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Bits (V : Type) := Sym2 V → Bool
abbrev Clone (V : Type) := V × Bits V

noncomputable def prob (u : Sym2 V → ℝ) (e : Sym2 V) := Real.sqrt (u e)

omit [Fintype V] [DecidableEq V] in
theorem prob_box {u : Sym2 V → ℝ} (hu : u ∈ Set.Icc 0 1) : prob u ∈ Set.Icc 0 1 := by
  exact ⟨fun e => Real.sqrt_nonneg _,fun e => (Real.sqrt_le_one.mpr (hu.2 e))⟩

def marked (x y : Clone V) : Bool := x.2 s(x.1,y.1) && y.2 s(x.1,y.1)

omit [Fintype V] [DecidableEq V] in
private theorem marked_symm (x y : Clone V) : marked x y = marked y x := by
  unfold marked
  rw [Sym2.eq_swap,Bool.and_comm]

noncomputable def mass (v : State V) (x : Clone V) :=
  v.1 x.1 * BitLaw.mass (prob v.2) x.2

noncomputable def col (M : FiniteModel V) (x y : Clone V) :=
  if marked x y then FiniteModel.other (M.color x.1 y.1) else M.color x.1 y.1

noncomputable def wt (M : FiniteModel V) (x y : Clone V) : ℝ :=
  if marked x y then 1 else M.weight x.1 y.1

noncomputable def realize (M : FiniteModel V) (v : State V) (hv : v ∈ domain V) :
    FiniteModel (Clone V) where
  vertexMass := mass v
  vertexMass_nonneg x := mul_nonneg (hv.1.1 _) (BitLaw.nonneg (prob_box hv.2) _)
  vertexMass_total := by
    rw [Fintype.sum_prod_type]
    simp only [mass,← mul_sum,BitLaw.total,mul_one]
    exact hv.1.2
  color := col M
  color_symm x y := by unfold col; rw [marked_symm x y,M.color_symm x.1 y.1]
  weight := wt M
  weight_symm x y := by unfold wt; rw [marked_symm x y,M.weight_symm x.1 y.1]
  weight_nonneg x y := by unfold wt; split <;> first | exact zero_le_one | exact M.weight_nonneg _ _
  weight_le_one x y := by unfold wt; split <;> first | exact le_rfl | exact M.weight_le_one _ _
  covers x y z h₁ h₂ := by
    have ha := M.weight_nonneg x.1 y.1
    have hb := M.weight_nonneg x.1 z.1
    have hc := M.weight_nonneg y.1 z.1
    cases hxy : marked x y <;> cases hxz : marked x z <;> cases hyz : marked y z <;>
      simp [wt,col,hxy,hxz,hyz] at h₁ h₂ ⊢ <;>
      first | exact M.covers _ _ _ h₁ h₂ | linarith

theorem point (M : FiniteModel V) (v : State V) (hv : v ∈ domain V)
    (x y : Clone V) (c : Color) : (realize M v hv).colorWeight c x y =
    if marked x y then switched M c x.1 y.1 else M.colorWeight c x.1 y.1 := by
  change (if col M x y = c then wt M x y else 0) = _
  by_cases h : marked x y
  · cases hh : M.color x.1 y.1 <;> cases c <;> simp [col,wt,h,hh,switched,FiniteModel.other]
  · simp [col,wt,h,FiniteModel.colorWeight]

private theorem average_pair (u : Sym2 V → ℝ) (hu : u ∈ Set.Icc 0 1)
    (e : Sym2 V) (a b : ℝ) :
    (∑ s : Bits V, BitLaw.mass (prob u) s *
      ∑ t : Bits V, BitLaw.mass (prob u) t * (if s e && t e then b else a)) =
        (1-u e)*a+u e*b := by
  let g (i j : Bool) : ℝ := if i && j then b else a
  change (∑ s,BitLaw.mass (prob u) s * ∑ t, BitLaw.mass (prob u) t * g (s e) (t e)) = _
  simp_rw [BitLaw.marginal (prob u) e (g _)]
  rw [BitLaw.marginal (prob u) e (fun i => (1-prob u e)*g i false+prob u e*g i true)]
  simp only [g,Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false,if_true]
  have hsq : prob u e * prob u e = u e := Real.mul_self_sqrt (hu.1 e)
  linear_combination (b-a)*hsq

/-- The realization preserves the red and blue fees separately and exactly. -/
theorem realize_fee (M : FiniteModel V) (v : State V) (hv : v ∈ domain V) (c : Color) :
    (realize M v hv).fee c = SwitchOptimization.fee M v c := by
  classical
  let p := v.1
  let m := BitLaw.mass (prob v.2)
  let f (x y : V) (s t : Bits V) : ℝ :=
    if s s(x,y) && t s(x,y) then switched M c x y else M.colorWeight c x y
  have array (x y : V) : (∑ s, m s * ∑ t, m t * f x y s t) = edge M v.2 c x y :=
    average_pair _ hv.2 .. 
  unfold FiniteModel.fee rowFee FlagSampling.expect
  simp_rw [point]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (f := fun y : Clone V => _)]
  change (∑ x, ∑ s, (p x*m s) * ∑ y, ∑ t, (p y*m t)*f x y s t) =
    ∑ x, p x * ∑ y, p y*edge M v.2 c x y
  apply sum_congr rfl
  intro x _
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← array x y]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  ring

end Jacobson.SwitchRealization

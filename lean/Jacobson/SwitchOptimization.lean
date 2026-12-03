import Jacobson.GapPrice
import Mathlib.Data.Sym.Sym2

/-! The attainable local alternatives at every edge of a fixed finite
template are its original state and the opposite color at weight one.
Optimize the product of the two strict fee gaps over all vertex masses
and all independent symmetric edge-switch probabilities. -/

namespace Jacobson.SwitchOptimization
open Finset FiniteModel Set
variable {V : Type} [Fintype V]

abbrev State (V : Type) := (V → ℝ) × (Sym2 V → ℝ)

def domain (V : Type) [Fintype V] : Set (State V) :=
  stdSimplex ℝ V ×ˢ Set.Icc 0 1

noncomputable def mix {I : Type} (a b : I → ℝ) (s : ℝ) (i : I) :=
  (1-s)*a i+s*b i

noncomputable def switched (M : FiniteModel V) (c : Color) (x y : V) : ℝ :=
  if M.color x y = c then 0 else 1

noncomputable def edge (M : FiniteModel V) (u : Sym2 V → ℝ) (c : Color) (x y : V) : ℝ :=
  (1-u s(x,y))*M.colorWeight c x y + u s(x,y)*switched M c x y

noncomputable def form (p d : V → ℝ) (w : V → V → ℝ) :=
  ∑ x, p x * ∑ y, d y * w x y

noncomputable def fee (M : FiniteModel V) (v : State V) (c : Color) :=
  form v.1 v.1 (edge M v.2 c)

noncomputable def cross (M : FiniteModel V) (v : State V) (p : V → ℝ) (c : Color) :=
  form p v.1 (edge M v.2 c)

private theorem symm_edge (M : FiniteModel V) (u : Sym2 V → ℝ) (c : Color) (x y : V) :
    edge M u c x y = edge M u c y x := by
  unfold edge switched
  rw [Sym2.eq_swap, M.colorWeight_symm c x y, M.color_symm x y]

private theorem lin_form₁ (p d a : V → ℝ) (w : V → V → ℝ) (s : ℝ) :
    form (mix p a s) d w = (1-s)*form p d w + s*form a d w := by
  unfold form mix
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

private theorem swap_form (p d : V → ℝ) (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) :
    form p d w = form d p w := by
  unfold form
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [hs x y]
  ring

private theorem lin_form₂ (p d a : V → ℝ) (w : V → V → ℝ)
    (hs : ∀ x y, w x y = w y x) (s : ℝ) :
    form d (mix p a s) w = (1-s)*form d p w + s*form d a w := by
  rw [swap_form d _ w hs,lin_form₁,swap_form p d w hs,swap_form a d w hs]

theorem vertex_path (M : FiniteModel V) (v : State V) (p : V → ℝ) (c : Color) (s : ℝ) :
    fee M (mix v.1 p s,v.2) c = (1-s)^2*fee M v c +
      2*s*(1-s)*cross M v p c + s^2*fee M (p,v.2) c := by
  unfold fee cross
  dsimp only
  rw [lin_form₁,lin_form₂ _ _ _ _ (symm_edge M _ _),lin_form₂ _ _ _ _ (symm_edge M _ _),
    swap_form v.1 p _ (symm_edge M _ _)]
  ring

theorem switch_path (M : FiniteModel V) (v : State V) (u : Sym2 V → ℝ) (c : Color) (s : ℝ) :
    fee M (v.1,mix v.2 u s) c = (1-s)*fee M v c + s*fee M (v.1,u) c := by
  have he (x y : V) : edge M (mix v.2 u s) c x y =
      (1-s)*edge M v.2 c x y+s*edge M u c x y := by unfold edge mix; ring
  unfold fee form
  dsimp only
  simp_rw [he,mul_add]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

private theorem mix_mass {p a : V → ℝ} (hp : p ∈ stdSimplex ℝ V)
    (ha : a ∈ stdSimplex ℝ V) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    mix p a s ∈ stdSimplex ℝ V := by
  refine ⟨fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (hp.1 x))
    (mul_nonneg hs.1 (ha.1 x)),?_⟩
  simp only [mix,sum_add_distrib,← mul_sum,hp.2,ha.2]
  ring

omit [Fintype V] in
private theorem mix_box {u a : Sym2 V → ℝ} (hu : u ∈ Set.Icc 0 1) (ha : a ∈ Set.Icc 0 1)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : mix u a s ∈ Set.Icc 0 1 := by
  constructor
  · intro e
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (hu.1 e)) (mul_nonneg hs.1 (ha.1 e))
  · intro e
    change (1-s)*u e+s*a e ≤ 1
    have h₁ := mul_le_mul_of_nonneg_left (show u e ≤ 1 from hu.2 e) (sub_nonneg.mpr hs.2)
    have h₂ := mul_le_mul_of_nonneg_left (show a e ≤ 1 from ha.2 e) hs.1
    linarith

private theorem zero_fee (M : FiniteModel V) (c : Color) :
    fee M (M.vertexMass,0) c = M.fee c := by
  simp [fee,form,edge,FiniteModel.fee,rowFee,FlagSampling.expect]

/-- One strictly positive common price simultaneously supports all allowed
vertex and edge directions. Both strict fee bounds persist at the optimum. -/
theorem exists_common_price (M : FiniteModel V) {k : ℝ} (hr : M.fee .red < k)
    (hb : M.fee .blue < k) : ∃ v ∈ domain V, ∃ q ∈ Set.Ioo (0:ℝ) 1,
      fee M v .red < k ∧ fee M v .blue < k ∧
      (∀ p ∈ stdSimplex ℝ V,
        q*fee M v .red+(1-q)*fee M v .blue ≤ q*cross M v p .red+(1-q)*cross M v p .blue) ∧
      ∀ u ∈ Set.Icc (0:Sym2 V → ℝ) 1,
        q*fee M v .red+(1-q)*fee M v .blue ≤ q*fee M (v.1,u) .red+(1-q)*fee M (v.1,u) .blue := by
  let obj (v : State V) := GapPrice.score k (fee M v .red) (fee M v .blue)
  have hcont : Continuous obj := by unfold obj GapPrice.score fee form edge; fun_prop
  have hz : (M.vertexMass,0) ∈ domain V :=
    ⟨⟨M.vertexMass_nonneg,M.vertexMass_total⟩,le_rfl,fun _ => zero_le_one⟩
  obtain ⟨v,hv,hm⟩ := ((isCompact_stdSimplex ℝ V).prod
    (isCompact_Icc (a := (0:Sym2 V → ℝ)) (b := 1))).exists_isMaxOn ⟨_,hz⟩ hcont.continuousOn
  have hp : 0 < obj (M.vertexMass,0) := GapPrice.score_pos_iff.mpr
    ⟨by simpa only [zero_fee] using hr,by simpa only [zero_fee] using hb⟩
  obtain ⟨hr',hb'⟩ := GapPrice.score_pos_iff.mp (hp.trans_le (hm hz))
  let A := k-fee M v .blue
  let B := k-fee M v .red
  have ha : 0 < A := sub_pos.mpr hb'
  have hb₂ : 0 < B := sub_pos.mpr hr'
  have hab := add_pos ha hb₂
  let q := A/(A+B)
  have hq : 1-q = B/(A+B) := by dsimp [q]; field_simp; ring
  have support {x y : ℝ} (h : 0 ≤ A*x+B*y) : 0 ≤ q*x+(1-q)*y := by
    rw [hq]
    unfold q
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
    exact div_nonneg h hab.le
  refine ⟨v,hv,q,⟨div_pos ha hab,(div_lt_iff₀ hab).mpr (by linarith)⟩,hr',hb',?_,?_⟩
  · intro p hp
    let f (c : Color) (s : ℝ) := (1-s)^2*fee M v c+2*s*(1-s)*cross M v p c+s^2*fee M (p,v.2) c
    have fd (c : Color) : HasDerivAt (f c) (2*(cross M v p c-fee M v c)) 0 := by
      have hi := hasDerivAt_id (0:ℝ)
      have hc := (hasDerivAt_const (0:ℝ) (1:ℝ)).sub hi
      have h := (((hc.pow 2).mul_const (fee M v c)).add
        (((hi.const_mul 2).mul hc).mul_const (cross M v p c))).add
        ((hi.pow 2).mul_const (fee M (p,v.2) c))
      convert h using 1 <;> first | rfl | (simp [f]; ring)
    have h := GapPrice.supporting_direction hr' hb' (by simp [f]) (by simp [f])
      (fd .red) (fd .blue) (by
        intro s hs
        have ho : obj (mix v.1 p s,v.2) ≤ obj v := hm ⟨mix_mass hv.1 hp hs,hv.2⟩
        simpa only [obj,vertex_path,f] using ho)
    have H := support (x := 2*(cross M v p .red-fee M v .red))
      (y := 2*(cross M v p .blue-fee M v .blue)) h
    linarith only [H]
  · intro u hu
    let f (c : Color) (s : ℝ) := (1-s)*fee M v c+s*fee M (v.1,u) c
    have fd (c : Color) : HasDerivAt (f c) (fee M (v.1,u) c-fee M v c) 0 := by
      have h := (((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id (0:ℝ))).mul_const
        (fee M v c)).add ((hasDerivAt_id (0:ℝ)).mul_const (fee M (v.1,u) c))
      convert h using 1 <;> first | rfl | (simp only [zero_sub,id_eq,zero_add]; ring)
    have h := GapPrice.supporting_direction hr' hb' (by simp [f]) (by simp [f])
      (fd .red) (fd .blue) (by
        intro s hs
        have ho : obj (v.1,mix v.2 u s) ≤ obj v := hm ⟨hv.1,mix_box hv.2 hu hs⟩
        simpa only [obj,switch_path,f] using ho)
    have H := support h
    linarith only [H]

end Jacobson.SwitchOptimization

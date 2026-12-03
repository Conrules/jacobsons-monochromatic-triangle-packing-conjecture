import Jacobson.SwitchConditions
import Jacobson.SwitchRealization

/-! Transfer price stationarity and the two pointwise cap inequalities from
the optimized edge probabilities to a single deterministic finite model. -/
namespace Jacobson.CappedReduction
open Finset FiniteModel SwitchOptimization SwitchRealization StationaryReduction
variable {V : Type} [Fintype V] [DecidableEq V]

private theorem zero_mark {v : State V} {x : Clone V} {e : Sym2 V}
    (he : v.2 e = 0) (hx : x.2 e = true) : mass v x = 0 := by
  unfold mass
  rw [show BitLaw.mass (prob v.2) x.2 = 0 from ?_,mul_zero]
  apply Finset.prod_eq_zero (mem_univ e)
  change (if x.2 e then prob v.2 e else 1-prob v.2 e) = 0
  simp [hx,prob,he]

private theorem one_mark {v : State V} {x : Clone V} {e : Sym2 V}
    (he : v.2 e = 1) (hx : x.2 e = false) : mass v x = 0 := by
  unfold mass
  rw [show BitLaw.mass (prob v.2) x.2 = 0 from ?_,mul_zero]
  apply Finset.prod_eq_zero (mem_univ e)
  change (if x.2 e then prob v.2 e else 1-prob v.2 e) = 0
  simp [hx,prob,he]

private theorem mark_support {v : State V} (hv : v ∈ domain V) (x y : Clone V)
    (hx : 0 < mass v x) (hy : 0 < mass v y) :
    (marked x y = true → 0 < v.2 s(x.1,y.1)) ∧
    (marked x y = false → v.2 s(x.1,y.1) < 1) := by
  let e := s(x.1,y.1)
  constructor
  · intro hm
    by_contra! hh
    have hz : v.2 e = 0 := le_antisymm hh (hv.2.1 _)
    have hh' := Bool.and_eq_true_iff.mp hm
    exact hx.ne' (zero_mark hz hh'.1)
  · intro hm
    by_contra! hh
    have ho : v.2 e = 1 := le_antisymm (hv.2.2 _) hh
    cases h₁ : x.2 e <;> cases h₂ : y.2 e
    all_goals first | exact hx.ne' (one_mark ho h₁) | exact hy.ne' (one_mark ho h₂) |
      simp [marked,← show e = s(x.1,y.1) from rfl,h₁,h₂] at hm

private theorem base_pos {v : State V} (hv : v ∈ domain V) {x : Clone V}
    (hx : 0 < mass v x) : 0 < v.1 x.1 := by
  exact pos_of_mul_pos_left hx (BitLaw.nonneg (prob_box hv.2) _)

private theorem conditional_price (M : FiniteModel V) {v : State V} (hv : v ∈ domain V)
    {q : ℝ} (hs : StationaryAndCapped M v q) (x y : Clone V)
    (hx : 0 < mass v x) (hy : 0 < mass v y) :
    oldPrice (realize M v hv) q x y = priced M q v.2 x.1 y.1 := by
  let a := oldPrice M q x.1 y.1
  let b := altPrice M q x.1 y.1
  let u := v.2 s(x.1,y.1)
  have hh := hs.2 _ _ (base_pos hv hx) (base_pos hv hy)
  have hm := mark_support hv x y hx hy
  have hu : u ∈ Set.Icc (0:ℝ) 1 := ⟨hv.2.1 _,hv.2.2 _⟩
  cases h : marked x y
  · have ha := hh.1 (hm.2 h)
    have he : oldPrice (realize M v hv) q x y = a := by simp [a,oldPrice,point,h]
    rw [he]
    change a = (1-u)*a+u*b
    rcases eq_or_lt_of_le hu.1 with hz|hp
    · rw [← hz]; ring
    · have h' : a=b := le_antisymm ha (hh.2 hp)
      rw [h']; ring
  · have hb := hh.2 (hm.1 h)
    have he : oldPrice (realize M v hv) q x y = b := by simp [b,oldPrice,altPrice,point,h]
    rw [he]
    change b = (1-u)*a+u*b
    rcases lt_or_eq_of_le hu.2 with hp|ho
    · have h' : a=b := le_antisymm (hh.1 hp) hb
      rw [h']; ring
    · rw [ho]; ring

/-- An actual monochromatic edge state must cost at most a full-weight
edge in the opposite color at the same two prices. -/
def EdgeCapped {A : Type} [Fintype A] (M : FiniteModel A) (q : ℝ) : Prop :=
  ∀ x y, 0 < M.vertexMass x → 0 < M.vertexMass y →
    oldPrice M q x y ≤ altPrice M q x y

private theorem realized_cap (M : FiniteModel V) {v : State V} (hv : v ∈ domain V)
    {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) (hs : StationaryAndCapped M v q) :
    EdgeCapped (realize M v hv) q := by
  intro x y hx hy
  have hh := hs.2 _ _ (base_pos hv hx) (base_pos hv hy)
  have hm := mark_support hv x y hx hy
  cases he : marked x y
  · have hn := hh.1 (hm.2 he)
    simpa [oldPrice,altPrice,colorWeight,switched,realize,col,wt,he] using hn
  · have hn := hh.2 (hm.1 he)
    have h₁ := mul_le_mul_of_nonneg_left (M.weight_le_one x.1 y.1) hq.1.le
    have h₂ := mul_le_mul_of_nonneg_left (M.weight_le_one x.1 y.1) (sub_nonneg.mpr hq.2.le)
    cases hc : M.color x.1 y.1 <;>
      simp [oldPrice,altPrice,colorWeight,switched,realize,col,wt,he,hc,FiniteModel.other] at hn ⊢ <;>
      linarith

private theorem priced_row {A : Type} [Fintype A] (M : FiniteModel A) (q : ℝ) (x : A) :
    q*M.rowFee .red x+(1-q)*M.rowFee .blue x = ∑ y,M.vertexMass y * oldPrice M q x y := by
  simp only [rowFee,FlagSampling.expect,oldPrice,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun y _ => by ring

private theorem realized_row (M : FiniteModel V) {v : State V} (hv : v ∈ domain V)
    {q : ℝ} (hs : StationaryAndCapped M v q) : RowStationary (realize M v hv) q := by
  let N := realize M v hv
  have row (x : Clone V) (hx : 0 < N.vertexMass x) :
      q*N.rowFee .red x+(1-q)*N.rowFee .blue x = form v.1 v.1 (priced M q v.2) := by
    rw [priced_row]
    calc
      _ = ∑ y, mass v y * priced M q v.2 x.1 y.1 := by
        apply sum_congr rfl
        intro y _
        change mass v y*_ = _
        rcases eq_or_lt_of_le (N.vertexMass_nonneg y) with hz|hy
        · change 0 = mass v y at hz
          rw [← hz,zero_mul,zero_mul]
        · rw [conditional_price M hv hs x y hx hy]
      _ = ∑ y, v.1 y * priced M q v.2 x.1 y := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro y _
        simp only [mass,mul_assoc,← mul_sum,← sum_mul,BitLaw.total,one_mul]
      _ = _ := hs.1 _ (base_pos hv hx)
  let t := form v.1 v.1 (priced M q v.2)
  have H (x : Clone V) : N.vertexMass x*(q*N.rowFee .red x+(1-q)*N.rowFee .blue x) =
      N.vertexMass x*t := by
    rcases eq_or_lt_of_le (N.vertexMass_nonneg x) with hz|hx
    · rw [← hz,zero_mul,zero_mul]
    · rw [row x hx]
  have integ := Finset.sum_congr (s₁ := (univ : Finset (Clone V))) rfl (fun x _ => H x)
  rw [← sum_mul,N.vertexMass_total,one_mul] at integ
  intro x hx
  change q*N.rowFee .red x+(1-q)*N.rowFee .blue x = q*N.fee .red+(1-q)*N.fee .blue
  rw [row x hx]
  change t = q*N.fee .red+(1-q)*N.fee .blue
  rw [← integ]
  simp only [FiniteModel.fee,FlagSampling.expect,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun y _ => by ring

/-- From any strict fee counterexample one obtains a single feasible,
finite deterministic model satisfying exact row stationarity and both
pointwise color caps at one strictly positive price. -/
theorem stationary_capped_witness (M : FiniteModel V) {k : ℝ}
    (hr : M.fee .red < k) (hb : M.fee .blue < k) :
    ∃ N : FiniteModel (Clone V), ∃ q ∈ Set.Ioo (0:ℝ) 1,
      N.fee .red < k ∧ N.fee .blue < k ∧ RowStationary N q ∧ EdgeCapped N q := by
  obtain ⟨v,hv,q,hq,hr',hb',hs⟩ := exists_stationary_capped_switch M hr hb
  refine ⟨realize M v hv,q,hq,?_,?_,realized_row M hv hs,realized_cap M hv hq hs⟩
  · simpa only [realize_fee] using hr'
  · simpa only [realize_fee] using hb'

theorem fractional_iff_stationary_capped : FractionalJacobsonLowerBound ↔
    ∀ (A : Type) [Fintype A] (N : FiniteModel A) (q : ℝ), q ∈ Set.Ioo (0:ℝ) 1 →
      RowStationary N q → EdgeCapped N q → (1/10:ℝ) ≤ max (N.fee .red) (N.fee .blue) := by
  constructor
  · intro hf A _ N _ _ _ _
    exact ExtremalValue.fractional_iff_closure.mp hf N.bothFees (subset_closure ⟨A,inferInstance,N,rfl⟩)
  · intro hall
    apply coverJacobsonLower_iff_fractional.mp
    by_contra hh
    obtain ⟨_,M,hr,hb⟩ := FiniteEmbedding.cheap_model_of_not_cover_lower hh
    obtain ⟨N,q,hq,hnR,hnB,hrow,hcap⟩ := stationary_capped_witness M hr hb
    exact (max_lt hnR hnB).not_ge (hall _ N q hq hrow hcap)

end Jacobson.CappedReduction

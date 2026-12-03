import Jacobson.KernelCriterion
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Algebra.Order.Archimedean

/-! Deterministic uniform finite blow-ups of a finite weighted model.
Weights and colors between two copies are evaluated at their original
vertices, including the case where those original vertices coincide. -/
namespace Jacobson.Blowup

open Finset Filter FiniteModel FiniteEmbedding EffectiveSupport
open scoped Topology

variable {V : Type} [Fintype V] (M : FiniteModel V)

noncomputable def multiplicity (D : ℕ) (v : V) : ℕ :=
  ⌊(D:ℝ)*M.vertexMass v⌋₊

abbrev Copies (D : ℕ) := (v : V) × Fin (multiplicity M D v)

noncomputable def count (D : ℕ) : ℕ := Fintype.card (Copies M D)

theorem count_eq (D : ℕ) : count M D = ∑ v, multiplicity M D v := by
  simp [count]

private theorem mult_bounds (D : ℕ) (v : V) :
    (D:ℝ)*M.vertexMass v - 1 ≤ multiplicity M D v ∧
    (multiplicity M D v:ℝ) ≤ (D:ℝ)*M.vertexMass v := by
  exact ⟨sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le,
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (M.vertexMass_nonneg _))⟩

theorem count_lower (D : ℕ) : D ≤ count M D + Fintype.card V := by
  have H := sum_le_sum (s := univ) (fun v _ => (mult_bounds M D v).1)
  simp only [sum_sub_distrib,← mul_sum,M.vertexMass_total,mul_one,sum_const,card_univ,nsmul_eq_mul] at H
  rw [show (∑ v,(multiplicity M D v:ℝ)) = (count M D:ℝ) by rw [count_eq,Nat.cast_sum]] at H
  have h : (D:ℝ) ≤ (count M D:ℝ)+Fintype.card V := by linarith
  exact_mod_cast h

theorem count_tendsto : Tendsto (count M) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  refine eventually_atTop.2 ⟨B+Fintype.card V,fun D hD => ?_⟩
  have h := count_lower M D
  omega

noncomputable def cloneMass (D : ℕ) (v : V) : ℝ :=
  (multiplicity M D v:ℝ)/count M D

private theorem tendsto_raw (v : V) :
    Tendsto (fun D : ℕ => (multiplicity M D v:ℝ)/D) atTop (𝓝 (M.vertexMass v)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  refine eventually_atTop.2 ⟨N,fun D hn => ?_⟩
  have H : 1/ε < (D:ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hD : (0:ℝ) < D := (by positivity : 0 < 1/ε).trans H
  have hx : (multiplicity M D v:ℝ)/(D:ℝ) ≤ M.vertexMass v :=
    (div_le_iff₀ hD).mpr (by simpa [mul_comm] using (mult_bounds M D v).2)
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx),neg_sub]
  apply (sub_lt_comm.mp ?_)
  apply (lt_div_iff₀ hD).mpr
  have h := (div_lt_iff₀ hε).mp H
  nlinarith only [h,(mult_bounds M D v).1,
    show (M.vertexMass v-ε)*(D:ℝ) = D*M.vertexMass v-D*ε by ring]

theorem cloneMass_tendsto (v : V) : Tendsto (fun D => cloneMass M D v) atTop (𝓝 (M.vertexMass v)) := by
  let r (D : ℕ) (v : V) := (multiplicity M D v:ℝ)/D
  have hr (v : V) : Tendsto (fun D => r D v) atTop (𝓝 (M.vertexMass v)) := tendsto_raw M v
  have hs : Tendsto (fun D => ∑ w, r D w) atTop (𝓝 1) := by
    have h := tendsto_finsetSum univ (fun w (_ : w ∈ (univ : Finset V)) => hr w)
    rwa [M.vertexMass_total] at h
  have hv := (hr v).div hs one_ne_zero
  rw [div_one] at hv
  refine hv.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with D hD
  have hpos : (D:ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  unfold cloneMass
  have he : (∑ w, r D w) = (count M D:ℝ)/D := by
    dsimp [r]
    rw [← sum_div,count_eq,Nat.cast_sum]
  change r D v / (∑ w, r D w) = _
  rw [he]
  change ((multiplicity M D v:ℝ)/(D:ℝ))/((count M D:ℝ)/D) = (multiplicity M D v:ℝ)/count M D
  rw [div_div_div_cancel_right₀ hpos]

/-- Pull back the actual colors and covers to the unweighted vertex type. -/
noncomputable def cloneCover (D : ℕ) : FiniteCover (Copies M D) where
  color a b := asBool (M.color a.1 b.1)
  weight a b := M.weight a.1 b.1
  color_symm a b := congrArg asBool (M.color_symm a.1 b.1)
  weight_symm a b := M.weight_symm a.1 b.1
  weight_nonneg a b := M.weight_nonneg a.1 b.1
  weight_le_one a b := M.weight_le_one a.1 b.1
  triangle := by
    intro a b d _ _ _ h₁ h₂
    have hinj : Function.Injective asBool := by intro x y h; cases x <;> cases y <;> simp_all [asBool]
    exact M.covers _ _ _ (hinj h₁) (hinj h₂)

noncomputable def cloneColoring [DecidableEq V] (D : ℕ) : Coloring (Copies M D) :=
  KernelCriterion.coloring (cloneCover M D)

noncomputable def coverWeight [DecidableEq V] (D : ℕ) (c : Bool) :
    Edge (Copies M D) → ℝ := KernelCriterion.colorCover (cloneCover M D) c

theorem coverWeight_feasible [DecidableEq V] (D : ℕ) (c : Bool) :
    IsFractionalCover (cloneColoring M D) (fromBool c) (coverWeight M D c) :=
  KernelCriterion.colorCover_feasible _ _

theorem cloneColoring_pair [DecidableEq V] (D : ℕ) {a b : Copies M D} (h : a ≠ b) :
    cloneColoring M D (pair a b h) = M.color a.1 b.1 := by
  rw [cloneColoring,KernelCriterion.coloring_pair]
  change fromBool (asBool _) = _
  cases M.color a.1 b.1 <;> rfl

theorem cloneClass_tendsto {I : Type*} [DecidableEq I] (label : V → I) (i : I) :
    Tendsto (fun D : ℕ => (((univ : Finset (Copies M D)).filter
        (fun x => label x.1=i)).card:ℝ)/(count M D:ℝ))
      atTop (𝓝 (∑ x ∈ (univ : Finset V).filter (fun x => label x=i), M.vertexMass x)) := by
  have he (D : ℕ) :
      (((univ : Finset (Copies M D)).filter (fun x => label x.1=i)).card:ℝ)/(count M D:ℝ) =
        ∑ x ∈ (univ : Finset V).filter (fun x => label x=i), cloneMass M D x := by
    have ec : ((univ : Finset (Copies M D)).filter (fun x => label x.1=i)).card =
        ∑ x ∈ (univ : Finset V).filter (fun x => label x=i), multiplicity M D x := by
      simp only [card_eq_sum_ones,sum_filter,Fintype.sum_sigma]
      apply sum_congr rfl
      intro x _
      by_cases h : label x=i <;> simp [h]
    rw [ec,Nat.cast_sum,sum_div]
    rfl
  simp_rw [he]
  exact tendsto_finsetSum _ (fun x _ => cloneMass_tendsto M x)

noncomputable def pairStat (M : FiniteModel V) (f : V → V → ℝ) : ℝ :=
  ∑ x, M.vertexMass x * ∑ y, M.vertexMass y * f x y

noncomputable def clonePairStat (D : ℕ) (f : V → V → ℝ) : ℝ :=
  (∑ a : Copies M D, ∑ b : Copies M D, f a.1 b.1)/(count M D:ℝ)^2

theorem clonePairStat_eq (D : ℕ) (f : V → V → ℝ) :
    clonePairStat M D f = ∑ x, cloneMass M D x * ∑ y, cloneMass M D y * f x y := by
  have num : (∑ a : Copies M D, ∑ b : Copies M D, f a.1 b.1) =
      ∑ x, (multiplicity M D x:ℝ)*∑ y, (multiplicity M D y:ℝ)*f x y := by
    simp only [Fintype.sum_sigma,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [clonePairStat,num,cloneMass]
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  have hinner : (∑ y, (multiplicity M D y:ℝ)/(count M D:ℝ)*f x y) =
      (∑ y, (multiplicity M D y:ℝ)*f x y)/(count M D:ℝ) := by
    rw [sum_div]
    apply sum_congr rfl
    intro y _
    ring
  rw [hinner]
  ring

theorem clonePairStat_tendsto (f : V → V → ℝ) :
    Tendsto (fun D => clonePairStat M D f) atTop (𝓝 (pairStat M f)) := by
  simp_rw [clonePairStat_eq]
  unfold pairStat
  apply tendsto_finsetSum
  intro x _
  apply (cloneMass_tendsto M x).mul
  exact tendsto_finsetSum _ fun y _ => (cloneMass_tendsto M y).mul tendsto_const_nhds


/-- A symmetric function on pairs of distinct vertices descends to an edge
function, whose value is specified by either ordering of the endpoints. -/
noncomputable def edgeFunction {A : Type*} [DecidableEq A] (f : A → A → ℝ)
    (e : Edge A) : ℝ :=
  let ends := card_eq_two.mp e.property
  f ends.choose ends.choose_spec.choose

theorem edgeFunction_pair {A : Type*} [DecidableEq A] (f : A → A → ℝ)
    (sym : ∀ x y, f x y = f y x) (x y : A) (h : x ≠ y) :
    edgeFunction f (pair x y h) = f x y := by
  let ends := card_eq_two.mp (pair x y h).property
  have he : ({x,y} : Finset A) = {ends.choose, ends.choose_spec.choose} :=
    ends.choose_spec.choose_spec.2
  change f ends.choose ends.choose_spec.choose = f x y
  rcases (pair_value_iff ..).1 he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact (congrArg₂ f h₁ h₂).symm
  · exact (congrArg₂ f h₂ h₁).symm.trans (sym y x)

theorem ordered_edge_sum {A : Type*} [Fintype A] [DecidableEq A] (f : A → A → ℝ)
    (sym : ∀ x y, f x y = f y x) :
    (∑ x, ∑ y, f x y) = 2 * coverMass (edgeFunction f) + ∑ x, f x x := by
  have h (x y : A) : f x y = extend 0 (edgeFunction f) x y + if x = y then f x x else 0 := by
    by_cases e : x = y
    · subst y
      simp [extend]
    · simp [extend,e,edgeFunction_pair f sym]
  calc
    _ = (∑ x : A, ∑ y : A, (extend 0 (edgeFunction f) x y + (if x = y then f x x else 0))) := by
      apply sum_congr rfl
      intro x _
      exact sum_congr rfl fun y _ => h x y
    _ = _ := by
      simp_rw [sum_add_distrib]
      simp [Finset.sum_ite_irrel,ordered_sum]

noncomputable def cloneEdgeStat [DecidableEq V] (D : ℕ) (f : V → V → ℝ) : ℝ :=
  2 * coverMass (edgeFunction (fun a b : Copies M D => f a.1 b.1)) / (count M D:ℝ)^2

private noncomputable def cloneDiagStat (D : ℕ) (f : V → V → ℝ) : ℝ :=
  (∑ a : Copies M D, f a.1 a.1)/(count M D:ℝ)^2

private theorem cloneDiagStat_tendsto (f : V → V → ℝ)
    (nonneg : ∀ a b, 0 ≤ f a b) (bound : ∀ a b, f a b ≤ 1) :
    Tendsto (fun D => cloneDiagStat M D f) atTop (𝓝 0) := by
  have hzero : Tendsto (fun D => (count M D:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (count_tendsto M))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
  · exact Eventually.of_forall fun D => div_nonneg (sum_nonneg fun a _ => nonneg _ _) (sq_nonneg _)
  · filter_upwards [(tendsto_atTop.1 (count_tendsto M)) 1] with D hD
    have hp : (0:ℝ) < count M D := by exact_mod_cast (show 0 < count M D by omega)
    have hnum : (∑ a : Copies M D, f a.1 a.1) ≤ (count M D:ℝ) := by
      simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,count] using
        (sum_le_sum (s := univ) (fun (a : Copies M D) _ => bound a.1 a.1))
    calc
      _ ≤ (count M D:ℝ)/(count M D:ℝ)^2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = _ := by field_simp

theorem cloneEdgeStat_tendsto [DecidableEq V] (f : V → V → ℝ)
    (sym : ∀ a b, f a b = f b a) (nonneg : ∀ a b, 0 ≤ f a b) (bound : ∀ a b, f a b ≤ 1) :
    Tendsto (fun D => cloneEdgeStat M D f) atTop (𝓝 (pairStat M f)) := by
  have H := (clonePairStat_tendsto M f).sub (cloneDiagStat_tendsto M f nonneg bound)
  rw [sub_zero] at H
  refine H.congr (fun D => ?_)
  rw [clonePairStat,cloneDiagStat,cloneEdgeStat,
    ordered_edge_sum _ (fun a b : Copies M D => sym a.1 b.1),add_div,add_sub_cancel_right]

theorem cloneCoverFee_tendsto [DecidableEq V] (c : Bool) :
    Tendsto (fun D => 2 * coverMass (coverWeight M D c) / (count M D:ℝ)^2)
      atTop (𝓝 (M.fee (fromBool c))) := by
  have he (D : ℕ) : coverWeight M D c =
      edgeFunction (fun a b : Copies M D => M.colorWeight (fromBool c) a.1 b.1) := by
    funext e
    obtain ⟨x,y,h,he⟩ := card_eq_two.mp e.property
    rw [show e = pair x y h from Subtype.ext he,coverWeight,KernelCriterion.colorCover_pair,
      edgeFunction_pair _ (fun a b => M.colorWeight_symm _ a.1 b.1)]
    change (if asBool (M.color x.1 y.1) = c then _ else _) = M.colorWeight _ x.1 y.1
    cases c <;> cases hcol : M.color x.1 y.1 <;> simp [cloneCover,colorWeight,asBool,fromBool,hcol]
  simp_rw [he]
  apply cloneEdgeStat_tendsto
  · exact M.colorWeight_symm _
  · exact M.colorWeight_nonneg _
  · intro x y
    unfold colorWeight
    split
    · exact M.weight_le_one _ _
    · norm_num

end Jacobson.Blowup

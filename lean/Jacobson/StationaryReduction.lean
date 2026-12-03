import Jacobson.FiniteStationarity
import Jacobson.ExtremalValue
import Mathlib.Analysis.Convex.StdSimplex

/-! A compact optimization of the vertex masses for a *fixed* finite
decoration. Every strict counterexample has a finite representative with
exactly stationary rows on its vertex support. -/

namespace Jacobson.StationaryReduction

open Finset FiniteModel FiniteStationarity
variable {V : Type} [Fintype V]

/-- Every vertex with positive probability has the same price-weighted row fee. -/
def RowStationary (M : FiniteModel V) (q : ℝ) : Prop :=
  ∀ x, 0 < M.vertexMass x →
    q * M.rowFee .red x + (1-q) * M.rowFee .blue x =
    q * M.fee .red + (1-q) * M.fee .blue

private noncomputable def costAt (M : FiniteModel V) (c : Color) (p : V → ℝ) : ℝ :=
  ∑ x, p x * ∑ y, p y * M.colorWeight c x y

private noncomputable def setMass (M : FiniteModel V) (p : V → ℝ)
    (hp : p ∈ stdSimplex ℝ V) : FiniteModel V := { M with
  vertexMass := p
  vertexMass_nonneg := hp.1
  vertexMass_total := hp.2 }

private theorem costAt_eq (M N : FiniteModel V)
    (hc : N.color = M.color) (hw : N.weight = M.weight) (c : Color) :
    costAt M c N.vertexMass = N.fee c := by
  simp only [costAt,fee,rowFee,FlagSampling.expect,colorWeight,hc,hw]

private theorem row_of_zero (M : FiniteModel V) {q : ℝ} (h : rowVariance M q = 0) :
    RowStationary M q := by
  change (∑ x, M.vertexMass x * (blend M q x * blend M q x)) = 0 at h
  intro x hx
  have pos (y : V) := mul_nonneg (M.vertexMass_nonneg y) (mul_self_nonneg (blend M q y))
  have le := Finset.single_le_sum (fun y (_ : y ∈ (univ : Finset V)) => pos y) (mem_univ x)
  rw [h] at le
  have zero : M.vertexMass x * (blend M q x * blend M q x) = 0 := le_antisymm le (pos _)
  have hb := mul_self_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left hx.ne')
  unfold blend centered at hb
  linarith only [hb]

/-- Changing only the vertex probabilities suffices for exact stationarity.
The maximum fee never increases, and *both* colors keep the same edge data. -/
theorem optimize_vertex_masses (M : FiniteModel V) :
    ∃ N : FiniteModel V, N.color = M.color ∧ N.weight = M.weight ∧
      max (N.fee .red) (N.fee .blue) ≤ max (M.fee .red) (M.fee .blue) ∧
      ∃ q ∈ Set.Icc (0:ℝ) 1, RowStationary N q := by
  let obj (p : V → ℝ) := max (costAt M .red p) (costAt M .blue p)
  have hcont : Continuous obj := by unfold obj costAt; fun_prop
  have hM : M.vertexMass ∈ stdSimplex ℝ V := ⟨M.vertexMass_nonneg,M.vertexMass_total⟩
  obtain ⟨p,hp,hopt⟩ := (isCompact_stdSimplex ℝ V).exists_isMinOn
    ⟨_,hM⟩ hcont.continuousOn
  let N := setMass M p hp
  have hN : obj p = max (N.fee .red) (N.fee .blue) := rfl
  refine ⟨N,rfl,rfl,?_,?_⟩
  · exact hopt hM
  obtain ⟨q,hq,K,hK,hc,hw⟩ := simultaneous_descent N
  have hk : K.vertexMass ∈ stdSimplex ℝ V := ⟨K.vertexMass_nonneg,K.vertexMass_total⟩
  have ho := hopt hk
  change obj p ≤ max (costAt M .red K.vertexMass) (costAt M .blue K.vertexMass) at ho
  rw [hN,costAt_eq M K hc hw,costAt_eq M K hc hw] at ho
  let a := (rowVariance N q)^2
  have hr : K.fee .red ≤ max (N.fee .red) (N.fee .blue) - a :=
    (hK .red).trans (sub_le_sub_right (le_max_left _ _) _)
  have hb : K.fee .blue ≤ max (N.fee .red) (N.fee .blue) - a :=
    (hK .blue).trans (sub_le_sub_right (le_max_right _ _) _)
  have h := ho.trans (max_le hr hb)
  change _ ≤ _ - (rowVariance N q)^2 at h
  exact ⟨q,hq,row_of_zero N (by nlinarith [sq_nonneg (rowVariance N q)])⟩

/-- This restriction of the fractional conjecture to finite stationary
models is an equivalence with the original uniform asymptotic statement. -/
theorem fractional_iff_finite_stationary : FractionalJacobsonLowerBound ↔
    ∀ (V : Type) [Fintype V] (M : FiniteModel V) (q : ℝ),
      q ∈ Set.Icc (0:ℝ) 1 → RowStationary M q →
      (1/10:ℝ) ≤ max (M.fee .red) (M.fee .blue) := by
  constructor
  · intro hf V _ M _ _ _
    exact ExtremalValue.fractional_iff_closure.mp hf M.bothFees
      (subset_closure ⟨V,inferInstance,M,rfl⟩)
  · intro hall
    apply coverJacobsonLower_iff_fractional.mp
    by_contra hh
    obtain ⟨_,M,hr,hb⟩ := FiniteEmbedding.cheap_model_of_not_cover_lower hh
    obtain ⟨N,_,_,hle,q,hq,hstat⟩ := optimize_vertex_masses M
    exact (max_lt hr hb).not_ge ((hall _ N q hq hstat).trans hle)

end Jacobson.StationaryReduction

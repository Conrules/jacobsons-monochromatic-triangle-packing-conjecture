import Jacobson.EffectiveSupportFinitePadding
import Jacobson.EffectiveSupportFiniteDegree
import Jacobson.StationaryDegree

namespace Jacobson

open Set Filter FlagSampling
open scoped Topology

namespace FiniteModel

variable {V : Type} [Fintype V]

private theorem rowFee_mem_Icc (M : FiniteModel V) (c : Color) (x : V) :
    M.rowFee c x ∈ Icc (0:ℝ) 1 := by
  have h₁ (a : Color) : 0 ≤ M.rowFee a x :=
    expect_nonneg M.vertexMass_nonneg (M.colorWeight_nonneg a x)
  have h₂ : M.rowFee .red x+M.rowFee .blue x ≤ 1 := (M.totalRowFee_bounds x).2
  refine ⟨h₁ c,?_⟩
  cases c <;> linarith only [h₁ .red,h₁ .blue,h₂]

theorem pad_rowFee_inc (M : FiniteModel V) (s : Color → ℝ)
    (hs : ∀ c, s c ∈ Icc (0:ℝ) 1) (c : Color) (x : V) :
    (M.pad s hs).rowFee c x-M.rowFee c x ∈ Icc (0:ℝ) 1 := by
  have hpoint (y : V) : M.colorWeight c x y ≤ (M.pad s hs).colorWeight c x y := by
    by_cases hc : M.color x y = c
    · simp only [colorWeight,pad,hc,if_true]
      nlinarith only [mul_nonneg (hs c).1 (sub_nonneg.mpr (M.weight_le_one x y))]
    · simp [colorWeight,pad,hc]
  have h : M.rowFee c x ≤ (M.pad s hs).rowFee c x := expect_mono M.vertexMass_nonneg hpoint
  exact ⟨sub_nonneg.mpr h,by linarith only [(M.rowFee_mem_Icc c x).1,((M.pad s hs).rowFee_mem_Icc c x).2]⟩

theorem pad_rowFee_inc_budget (M : FiniteModel V) (s : Color → ℝ)
    (hs : ∀ c, s c ∈ Icc (0:ℝ) 1) (x : V) {k : ℝ} (hk : ∀ c, s c ≤ k) :
    ((M.pad s hs).rowFee .red x-M.rowFee .red x)+((M.pad s hs).rowFee .blue x-M.rowFee .blue x) ≤
      k*(1-M.totalRowFee x) := by
  let P := M.pad s hs
  have hpoint (y : V) : P.weight x y ≤ (1-k)*M.weight x y+k*1 := by
    have h := mul_le_mul_of_nonneg_right (hk (M.color x y)) (sub_nonneg.mpr (M.weight_le_one x y))
    change (1-s (M.color x y))*M.weight x y+s (M.color x y) ≤ _
    nlinarith only [h]
  have hmean := expect_mono M.vertexMass_nonneg hpoint
  have hDP : P.totalRowFee x = expect M.vertexMass (P.weight x) := P.totalRowFee_eq_expect_weight x
  have hM : M.totalRowFee x = expect M.vertexMass (M.weight x) := M.totalRowFee_eq_expect_weight x
  have he : expect M.vertexMass (fun _ => (1:ℝ)) = 1 := by
    simp [FlagSampling.expect,M.vertexMass_total]
  rw [expect_linear,he,← hM,← hDP] at hmean
  unfold totalRowFee at hmean ⊢
  linarith only [hmean]

end FiniteModel

namespace StationaryDegree

open FiniteModel MomentLimit StationaryReduction
open EffectiveSupport.Sampling

/-- The four degree bounds in the stationary variance certificate have
this common error test. Nonpositive values mean that all hold. -/
noncomputable def degreeViolation (r b : ℝ) : ℝ :=
  let D := r+b
  max (lowerDegree-D) (max (D-upperDegree) (max ((D-lowerDegree)*(D-upperDegree))
    ((D-1/5)^2-spread^2*(r-b)^2-degreeError*(2*spread*upperDegree+degreeError))))

theorem degreeViolation_le_iff {r b ε : ℝ} :
    degreeViolation r b ≤ ε ↔
      lowerDegree-(r+b) ≤ ε ∧
      r+b-upperDegree ≤ ε ∧
      (r+b-lowerDegree)*(r+b-upperDegree) ≤ ε ∧
      (r+b-1/5)^2-spread^2*(r-b)^2-degreeError*(2*spread*upperDegree+degreeError) ≤ ε := by
  simp only [degreeViolation, max_le_iff]

private theorem continuous_degreeViolation : Continuous (fun x : ℝ × ℝ => degreeViolation x.1 x.2) := by
  unfold degreeViolation
  fun_prop

private theorem degreeViolation_at_stationary_row {h t A B eR eB : ℝ}
    (hh₀ : a₀ ≤ h) (hh₁ : h ≤ 1/2) (ht₀ : c₀ ≤ t) (ht₁ : t ≤ 1/10)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (heR : 0 ≤ eR) (heB : 0 ≤ eB) (hE : eR+eB ≤ Λ*(1-(A+B)))
    (hs : h*A+(1-h)*B=t) : degreeViolation (A+eR) (B+eB) ≤ 0 := by
  obtain ⟨hL,hU,hP,hQ⟩ := padded_degree_rows hh₀ hh₁ ht₀ ht₁ hA hB heR heB hE hs
  exact degreeViolation_le_iff.2 ⟨by linarith only [hL],by linarith only [hU],hP,by linarith only [hQ]⟩

private theorem pad_parameter_limit {S : ℕ → Example} {t : ℝ}
    (h : Tendsto (fun n => (S n).model.bothFees) atTop (𝓝 (t,t))) :
    Tendsto (fun n => (15/2)*(1/10-min ((S n).model.fee .red) ((S n).model.fee .blue)))
      atTop (𝓝 ((15/2)*(1/10-t))) := by
  have hmin := h.fst_nhds.min h.snd_nhds
  have hone : Tendsto (fun _ : ℕ => (1/10:ℝ)) atTop (𝓝 (1/10)) := tendsto_const_nhds
  simpa only [FiniteModel.bothFees,min_self] using (hone.sub hmin).const_mul (15/2)

/-- Exact finite stationarity and the common affine padding imply all
degree rows with arbitrarily small uniform error. Compactness is used
only on the four real numbers at an offending vertex. -/
theorem eventually_padded_degree_rows {S : ℕ → Example} {price : ℕ → ℝ}
    (P : SequencePadding S) {t θ : ℝ}
    (hlim : Tendsto (fun n => ((S n).model.bothFees,price n)) atTop (𝓝 ((t,t),θ)))
    (hstat : ∀ n, RowStationary (S n).model (price n))
    (hθ : θ ∈ Icc a₀ (1/2)) (ht : t ∈ Icc c₀ (1/10))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, 0 < (S n).model.vertexMass x →
      degreeViolation ((P.model n).rowFee .red x) ((P.model n).rowFee .blue x) ≤ ε := by
  by_contra h
  have hfreq : ∃ᶠ n in atTop, ∃ x, 0 < (S n).model.vertexMass x ∧
      ε < degreeViolation ((P.model n).rowFee .red x) ((P.model n).rowFee .blue x) := by
    rw [Filter.Frequently]
    intro hn
    apply h
    filter_upwards [hn] with n hp x hx
    exact not_lt.mp fun hbad => hp ⟨x,hx,hbad⟩
  have hex (k : ℕ) : ∃ n ≥ k, ∃ x, 0 < (S n).model.vertexMass x ∧
      ε < degreeViolation ((P.model n).rowFee .red x) ((P.model n).rowFee .blue x) :=
    frequently_atTop.1 hfreq k
  choose idx hidx x hx hbad using hex
  have hco : Tendsto idx atTop atTop := tendsto_atTop_mono hidx tendsto_id
  let A (k : ℕ) := (S (idx k)).model.rowFee .red (x k)
  let B (k : ℕ) := (S (idx k)).model.rowFee .blue (x k)
  let eR (k : ℕ) := (P.model (idx k)).rowFee .red (x k)-A k
  let eB (k : ℕ) := (P.model (idx k)).rowFee .blue (x k)-B k
  let data (k : ℕ) : ℝ × ℝ × ℝ × ℝ := (A k,B k,eR k,eB k)
  let box := (Icc (0:ℝ) 1) ×ˢ ((Icc (0:ℝ) 1) ×ˢ ((Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)))
  have hbox : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hdata (k : ℕ) : data k ∈ box :=
    ⟨(S (idx k)).model.rowFee_mem_Icc .red (x k),(S (idx k)).model.rowFee_mem_Icc .blue (x k),
      (S (idx k)).model.pad_rowFee_inc (P.parameter (idx k)) (P.unit_interval (idx k)) .red (x k),
      (S (idx k)).model.pad_rowFee_inc (P.parameter (idx k)) (P.unit_interval (idx k)) .blue (x k)⟩
  obtain ⟨r,hr,φ,hφ,hD⟩ := hbox.tendsto_subseq hdata
  have hAlong := hco.comp hφ.tendsto_atTop
  let a := r.1
  let b := r.2.1
  let p := r.2.2.1
  let q := r.2.2.2
  have hA : Tendsto (fun k => A (φ k)) atTop (𝓝 a) := hD.fst_nhds
  have hB : Tendsto (fun k => B (φ k)) atTop (𝓝 b) := hD.snd_nhds.fst_nhds
  have heR : Tendsto (fun k => eR (φ k)) atTop (𝓝 p) := hD.snd_nhds.snd_nhds.fst_nhds
  have heB : Tendsto (fun k => eB (φ k)) atTop (𝓝 q) := hD.snd_nhds.snd_nhds.snd_nhds
  have hq : Tendsto (fun k => price (idx (φ k))) atTop (𝓝 θ) := hlim.snd_nhds.comp hAlong
  have hq' : Tendsto (fun k => 1-price (idx (φ k))) atTop (𝓝 (1-θ)) := tendsto_const_nhds.sub hq
  have hs : θ*a+(1-θ)*b=t := by
    apply tendsto_nhds_unique ((hq.mul hA).add (hq'.mul hB))
    have hpt (k : ℕ) : price (idx (φ k))*A (φ k)+(1-price (idx (φ k)))*B (φ k) =
        (S (idx (φ k))).model.pricedFee (price (idx (φ k))) :=
      hstat (idx (φ k)) (x (φ k)) (hx (φ k))
    have hc : Tendsto (fun k => (S (idx (φ k))).model.pricedFee (price (idx (φ k)))) atTop (𝓝 t) :=
      (CappedLimit.pricedFee_tendsto hlim).comp hAlong
    exact hc.congr' (Eventually.of_forall fun k => (hpt k).symm)
  let cap (n : ℕ) := (15/2)*(1/10-min ((S n).model.fee .red) ((S n).model.fee .blue))
  have hcap : Tendsto (fun k => cap (idx (φ k))) atTop (𝓝 ((15/2)*(1/10-t))) :=
    (pad_parameter_limit hlim.fst_nhds).comp hAlong
  have hDcomp : Tendsto (fun k => 1-(A (φ k)+B (φ k))) atTop (𝓝 (1-(a+b))) :=
    tendsto_const_nhds.sub (hA.add hB)
  have hBound : p+q ≤ ((15/2)*(1/10-t))*(1-(a+b)) := by
    apply le_of_tendsto_of_tendsto (heR.add heB) (hcap.mul hDcomp)
    filter_upwards [P.parameter_bound.filter_mono hAlong] with k hk
    apply (S (idx (φ k))).model.pad_rowFee_inc_budget (P.parameter (idx (φ k)))
      (P.unit_interval (idx (φ k))) (x (φ k))
    intro c
    apply (hk c).trans
    have hc : min ((S (idx (φ k))).model.fee .red) ((S (idx (φ k))).model.fee .blue) ≤
        (S (idx (φ k))).model.fee c := by
      cases c
      · exact min_le_left _ _
      · exact min_le_right _ _
    change (15/2)*(1/10-(S (idx (φ k))).model.fee c) ≤ _
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hc _) (by norm_num)
  have hsum : a+b ≤ 1 :=
    le_of_tendsto (hA.add hB) (Eventually.of_forall fun k => ((S (idx (φ k))).model.totalRowFee_bounds (x (φ k))).2)
  have hΛ : (15/2)*(1/10-t) ≤ Λ := by unfold Λ; linarith only [ht.1]
  have hBnd := hBound.trans (mul_le_mul_of_nonneg_right hΛ (sub_nonneg.mpr hsum))
  have hnonpos : degreeViolation (a+p) (b+q) ≤ 0 :=
    degreeViolation_at_stationary_row hθ.1 hθ.2 ht.1 ht.2 hr.1.1 hr.2.1.1
      hr.2.2.1.1 hr.2.2.2.1 hBnd hs
  have hRed (k : ℕ) : (P.model (idx k)).rowFee .red (x k) = A k+eR k := by
    dsimp [eR]; ring
  have hBlue (k : ℕ) : (P.model (idx k)).rowFee .blue (x k) = B k+eB k := by
    dsimp [eB]; ring
  have hcv := continuous_degreeViolation.continuousAt.tendsto.comp
    ((hA.add heR).prodMk_nhds (hB.add heB))
  have hpos : ε ≤ degreeViolation (a+p) (b+q) :=
    ge_of_tendsto hcv (Eventually.of_forall fun k => by
      simpa only [Function.comp_apply, hRed, hBlue] using (hbad (φ k)).le)
  exact hε.not_ge (hpos.trans hnonpos)

#print axioms FiniteModel.pad_rowFee_inc_budget
#print axioms eventually_padded_degree_rows

end StationaryDegree

end Jacobson

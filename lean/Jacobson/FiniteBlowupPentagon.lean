
import Jacobson.FiniteBlowup
import Jacobson.PentagonWrongEdges

/-! Transfer the class and error statistics needed by the five-part
packing lemma from a finite weighted model to ordinary finite graphs. -/
namespace Jacobson.Blowup

open Finset Filter FiniteModel FiniteEmbedding Pentagon
open scoped Topology

variable {V : Type} [Fintype V] [DecidableEq V] (M : FiniteModel V)
    (label : V → Fin 5)

noncomputable def wrongPair (x y : V) : ℝ :=
  if label x ≠ label y ∧ M.color x y ≠ BadModel.templateColor (label x) (label y) then 1 else 0

omit [DecidableEq V] in
theorem wrongPair_symm (x y : V) : wrongPair M label x y = wrongPair M label y x := by
  unfold wrongPair
  rw [M.color_symm y x,templateColor_symmetric (label y) (label x)]
  simp only [ne_comm (a := label y) (b := label x)]

noncomputable def wrongMass : ℝ := pairStat M (wrongPair M label)/2

theorem cloneWrong_tendsto :
    Tendsto (fun D : ℕ => ((wrongCrossEdges (cloneColoring M D) (fun a => label a.1)).card:ℝ)
      /(count M D:ℝ)^2) atTop (𝓝 (wrongMass M label)) := by
  have h (D : ℕ) :
      coverMass (edgeFunction (fun a b : Copies M D => wrongPair M label a.1 b.1)) =
        ((wrongCrossEdges (cloneColoring M D) (fun a => label a.1)).card:ℝ) := by
    have he (e : Edge (Copies M D)) :
        edgeFunction (fun a b : Copies M D => wrongPair M label a.1 b.1) e =
          if e ∈ wrongCrossEdges (cloneColoring M D) (fun a => label a.1) then 1 else 0 := by
      obtain ⟨a,b,hab,he⟩ := card_eq_two.mp e.property
      rw [show e = pair a b hab from Subtype.ext he,edgeFunction_pair _ (fun a b => wrongPair_symm M label a.1 b.1)]
      have hh : pair a b hab ∈ wrongCrossEdges (cloneColoring M D) (fun a => label a.1) ↔
          label a.1 ≠ label b.1 ∧ M.color a.1 b.1 ≠
            BadModel.templateColor (label a.1) (label b.1) := by
        have h := wrongCross_pair_iff (cloneColoring M D) (fun a => label a.1) a b hab
        change pair a b hab ∈ _ ↔ label a.1 ≠ label b.1 ∧
          cloneColoring M D (pair a b hab) ≠ BadModel.templateColor (label a.1) (label b.1) at h
        rw [cloneColoring_pair] at h
        exact h
      simp [wrongPair,hh]
    unfold coverMass
    simp_rw [he]
    rw [← sum_filter]
    simp
  have H := cloneEdgeStat_tendsto M (wrongPair M label) (wrongPair_symm M label)
    (fun a b => by unfold wrongPair; split <;> norm_num)
    (fun a b => by unfold wrongPair; split <;> norm_num)
  refine (H.div_const 2).congr (fun D => ?_)
  rw [cloneEdgeStat,h]
  ring

/-- Strict class and deviation bounds on the original finite weighted model
hold for all sufficiently fine blow-ups. -/
theorem eventually_near_template {l u δ : ℝ}
    (hmass : ∀ i, (∑ x ∈ (univ : Finset V).filter (fun x => label x = i), M.vertexMass x) ∈
      Set.Ioo l u) (hwrong : wrongMass M label < δ) :
    ∀ᶠ D in atTop, (∀ i, (((univ : Finset (Copies M D)).filter
        (fun x => label x.1=i)).card:ℝ)/(count M D:ℝ) ∈ Set.Ioo l u) ∧
      ((wrongCrossEdges (cloneColoring M D) (fun a => label a.1)).card:ℝ)/(count M D:ℝ)^2 < δ := by
  refine Filter.Eventually.and ?_ ((cloneWrong_tendsto M label).eventually_lt_const hwrong)
  apply Filter.eventually_all.2
  intro i
  exact (cloneClass_tendsto M label i).eventually_mem (isOpen_Ioo.mem_nhds (hmass i))



/-- An asymptotically sharp packing on arbitrarily fine blow-ups rules out
two strictly cheap covers in the underlying weighted model. -/
theorem fee_ge_of_frequently_clone_packing {A : ℝ}
    (pack : ∃ᶠ D in atTop, ∃ c : Color, ∃ x : Triangle (Copies M D) → ℝ,
      IsFractionalPacking (cloneColoring M D) c x ∧
        (count M D:ℝ)^2/20-A*(count M D:ℝ) ≤ packingMass x) :
    (1/10:ℝ) ≤ max (M.fee .red) (M.fee .blue) := by
  let b := max (M.fee .red) (M.fee .blue)
  by_contra! hf
  let mid := (b+1/10)/2
  have hb : b < mid := by dsimp [mid]; linarith only [hf]
  have hm : mid < 1/10 := by dsimp [mid]; linarith only [hf]
  have hc (c : Bool) : M.fee (fromBool c) < mid := by
    cases c
    · exact (le_max_left ..).trans_lt hb
    · exact (le_max_right ..).trans_lt hb
  have hfees (c : Bool) := (cloneCoverFee_tendsto M c).eventually_lt_const (hc c)
  have hlow : Tendsto (fun D => (1/10:ℝ) - (2*A)*(count M D:ℝ)⁻¹)
      atTop (𝓝 (1/10)) := by
    have hInv : Tendsto (fun D => (count M D:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (count_tendsto M))
    simpa only [mul_zero,sub_zero] using
      (tendsto_const_nhds (x := (1/10:ℝ))).sub ((tendsto_const_nhds (x := 2*A)).mul hInv)

  have hev := (hlow.eventually_const_lt hm).and
    (((tendsto_atTop.1 (count_tendsto M)) 1).and (eventually_all.2 hfees))
  obtain ⟨D,⟨c,x,hx,hbound⟩,hD,hN,hfee⟩ := (pack.and_eventually hev).exists
  have hp : (0:ℝ)<count M D := by
    exact_mod_cast (show 0<count M D from hN)
  let cb := asBool c
  have ec : fromBool cb = c := by cases c <;> rfl
  have hw := coverWeight_feasible M D cb
  rw [ec] at hw
  have hweak := hbound.trans (packingMass_le_coverMass hx hw)
  have hl : ((1/10:ℝ)-(2*A)*(count M D:ℝ)⁻¹) ≤
      2 * coverMass (coverWeight M D cb)/(count M D:ℝ)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hp)).mpr
    calc
      _ = 2*((count M D:ℝ)^2/20-A*(count M D:ℝ)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hweak (by norm_num)
  exact (lt_of_lt_of_le hD hl).not_ge (hfee cb).le

/-- Passing the same model's covers and its class sizes to one blow-up,
a local packing result forces the maximum ordered fee to be at least a tenth. -/
theorem fee_ge_of_near_packing {l u δ A : ℝ} {N : ℕ}
    (hmass : ∀ i, (∑ x ∈ (univ : Finset V).filter (fun x => label x = i), M.vertexMass x) ∈
      Set.Ioo l u) (hwrong : wrongMass M label < δ)
    (pack : ∀ {W : Type} [Fintype W] [DecidableEq W] (χ : Coloring W) (p : W → Fin 5),
      N ≤ Fintype.card W →
      (∀ i, (((univ : Finset W).filter (fun x => p x = i)).card:ℝ)/(Fintype.card W:ℝ) ∈
        Set.Ioo l u) →
      ((wrongCrossEdges χ p).card:ℝ) < δ * (Fintype.card W:ℝ)^2 →
      ∃ c : Color, ∃ x : Triangle W → ℝ, IsFractionalPacking χ c x ∧
        (Fintype.card W:ℝ)^2/20-A*(Fintype.card W:ℝ) ≤ packingMass x) :
    (1/10:ℝ) ≤ max (M.fee .red) (M.fee .blue) := by
  apply fee_ge_of_frequently_clone_packing M (A:=A)
  apply Filter.Eventually.frequently
  filter_upwards [eventually_near_template M label hmass hwrong,
    (tendsto_atTop.1 (count_tendsto M)) (max 1 N)] with D ⟨hclass,hcross⟩ hN
  have hp : (0:ℝ)<count M D := by
    exact_mod_cast (show 0<count M D from (le_max_left 1 N).trans hN)
  exact pack (cloneColoring M D) (fun a => label a.1)
    ((le_max_right _ _).trans hN) hclass ((div_lt_iff₀ (sq_pos_of_pos hp)).mp hcross)

end Jacobson.Blowup


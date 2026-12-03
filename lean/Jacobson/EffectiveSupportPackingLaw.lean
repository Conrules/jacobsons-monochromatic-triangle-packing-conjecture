import Jacobson.EffectiveSupportEmpirical
import Jacobson.Slackness

namespace Jacobson.EffectiveSupport.CompactPacking

open MeasureTheory Finset
open Jacobson.WeightLimits
open scoped BigOperators NNReal

private noncomputable def atoms {I Z : Type*} [Fintype I] [MeasurableSpace Z]
    (a : I → Z) (v : I → ℝ) : FiniteMeasure Z :=
  ⟨Measure.sum (fun i => ENNReal.ofReal (v i) • Measure.dirac (a i)), by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun i _ => by simp⟩

private theorem integral_atoms {I Z : Type*} [Fintype I] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (a : I → Z) (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (f : Z → ℝ) :
    (∫ w, f w ∂(atoms a v : Measure Z)) = ∑ i, v i*f (a i) := by
  change (∫ w, f w ∂Measure.sum (fun i => ENNReal.ofReal (v i) • Measure.dirac (a i))) = _
  rw [integral_sum_dirac (fun i => ENNReal.ofReal_ne_top), tsum_fintype]
  simp only [ENNReal.toReal_ofReal (hv _), smul_eq_mul]

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem triangle_card (t : Triangle V) : (triangleEdges t).card = 3 := by
  have himage : (triangleEdges t).image Subtype.val = t.val.powersetCard 2 := by
    ext s
    simp only [mem_image, mem_triangleEdges, mem_powersetCard]
    exact ⟨fun ⟨e, he, heq⟩ => heq ▸ ⟨he,e.property⟩,
      fun ⟨hs,hc⟩ => ⟨⟨s,hc⟩,hs,rfl⟩⟩
  have h := congrArg Finset.card himage
  rwa [card_image_of_injective _ Subtype.val_injective, card_powersetCard, t.property] at h

private noncomputable def enumerateEdges (t : Triangle V) : Fin 3 ≃ ↥(triangleEdges t) :=
  (Finset.equivFinOfCardEq (triangle_card t)).symm

private noncomputable def trianglePoint (w : Edge V → Weight) (t : Triangle V) : Weights :=
  (w (enumerateEdges t 0).val, w (enumerateEdges t 1).val, w (enumerateEdges t 2).val)

private theorem sum_trianglePoint (w : Edge V → Weight) (t : Triangle V) (f : Weight → ℝ) :
    f (w₁ (trianglePoint w t)) + f (w₂ (trianglePoint w t)) + f (w₃ (trianglePoint w t)) =
      ∑ e ∈ triangleEdges t, f (w e) := by
  have hs := (enumerateEdges t).sum_comp (fun e : ↥(triangleEdges t) => f (w e.val))
  calc
    _ = ∑ i : Fin 3, f (w (enumerateEdges t i).val) := by
      simp [Fin.sum_univ_succ, trianglePoint, w₁, w₂, w₃, add_assoc]
    _ = ∑ e : ↥(triangleEdges t), f (w e.val) := hs
    _ = _ := Finset.sum_coe_sort (s := triangleEdges t) (f := fun e => f (w e))

noncomputable def coloredEdgeLaw (χ : Coloring V) (c : Color) (w : Edge V → Weight)
    (ρ : ℝ≥0) : FiniteMeasure Weight :=
  atoms w (fun e => if χ e = c then (ρ:ℝ) else 0)

noncomputable def missingLaw (χ : Coloring V) (c : Color) (w : Edge V → Weight)
    (x : Triangle V → ℝ) (ρ : ℝ≥0) : FiniteMeasure Weight :=
  atoms w (fun e => if χ e = c then (ρ:ℝ)*(1-edgeLoad x e) else 0)

noncomputable def triangleLaw (w : Edge V → Weight) (x : Triangle V → ℝ)
    (ρ : ℝ≥0) : FiniteMeasure Weights :=
  atoms (trianglePoint w) (fun t => (ρ:ℝ)*x t)

omit [DecidableEq V] in
theorem coloredEdgeLaw_integral (χ : Coloring V) (c : Color) (w : Edge V → Weight)
    (ρ : ℝ≥0) (f : Weight → ℝ) :
    (∫ a, f a ∂(coloredEdgeLaw χ c w ρ : Measure Weight)) =
      (ρ:ℝ)*∑ e, if χ e = c then f (w e) else 0 := by
  rw [coloredEdgeLaw, integral_atoms w _ (fun e => by split <;> positivity) f, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  split <;> simp_all

theorem missingLaw_integral (χ : Coloring V) (c : Color) (w : Edge V → Weight)
    (x : Triangle V → ℝ) (ρ : ℝ≥0) (hx : IsFractionalPacking χ c x) (f : Weight → ℝ) :
    (∫ a, f a ∂(missingLaw χ c w x ρ : Measure Weight)) =
      (ρ:ℝ)*∑ e, if χ e = c then (1-edgeLoad x e)*f (w e) else 0 := by
  have hnonneg (e : Edge V) : 0 ≤ if χ e = c then (ρ:ℝ)*(1-edgeLoad x e) else 0 := by
    split
    · exact mul_nonneg ρ.coe_nonneg (sub_nonneg.mpr (hx.2.2 e))
    · exact le_rfl
  rw [missingLaw, integral_atoms w _ hnonneg f, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  split <;> simp_all [mul_assoc]

theorem triangleLaw_integral (w : Edge V → Weight) (x : Triangle V → ℝ)
    (ρ : ℝ≥0) (hx : ∀ t, 0 ≤ x t) (f : Weights → ℝ) :
    (∫ a, f a ∂(triangleLaw w x ρ : Measure Weights)) =
      (ρ:ℝ)*∑ t, x t*f (trianglePoint w t) := by
  rw [triangleLaw, integral_atoms _ _ (fun t => mul_nonneg ρ.coe_nonneg (hx t)) f, Finset.mul_sum]
  simp only [mul_assoc]

private theorem loaded_integral (τ : FiniteMeasure Weights) (f : BoundedContinuousFunction Weight ℝ) :
    (∫ a, f a ∂(loaded τ : Measure Weight)) =
      ∫ a, (f (w₁ a)+f (w₂ a)+f (w₃ a)) ∂(τ : Measure Weights) := by
  have h₁ : Measurable w₁ := measurable_fst
  have h₂ : Measurable w₂ := measurable_fst.comp measurable_snd
  have h₃ : Measurable w₃ := measurable_snd.comp measurable_snd
  have hmap (g : Weights → Weight) (hg : Measurable g) :
      (∫ a, f a ∂(τ.map g : Measure Weight)) = ∫ a, f (g a) ∂(τ : Measure Weights) := by
    rw [FiniteMeasure.toMeasure_map]
    exact integral_map hg.aemeasurable f.continuous.measurable.aestronglyMeasurable
  have hi (g : Weights → Weight) (hg : Measurable g) :
      Integrable (fun a => f (g a)) (τ : Measure Weights) :=
    ((f.integrable (τ.map g : Measure Weight)).comp_measurable hg)
  have hi' (g : Weights → Weight) := f.integrable (τ.map g : Measure Weight)
  have hi₁ := hi w₁ h₁
  have hi₂ := hi w₂ h₂
  have hi₃ := hi w₃ h₃
  have hi₁₂ : Integrable (fun a => f (w₁ a)+f (w₂ a)) (τ : Measure Weights) := hi₁.add hi₂
  unfold loaded
  simp only [FiniteMeasure.toMeasure_add]
  rw [integral_add_measure ((hi' w₁).add_measure (hi' w₂)) (hi' w₃),
    integral_add_measure (hi' w₁) (hi' w₂), hmap w₁ h₁, hmap w₂ h₂, hmap w₃ h₃]
  have hpair := congrArg (fun x => x + ∫ a, f (w₃ a) ∂(τ : Measure Weights)) (integral_add hi₁ hi₂)
  exact hpair.symm.trans (integral_add hi₁₂ hi₃).symm

private theorem load_eq_zero_off_color {χ : Coloring V} {c : Color}
    {x : Triangle V → ℝ} (hx : IsFractionalPacking χ c x)
    (e : Edge V) (he : χ e ≠ c) : edgeLoad x e = 0 := by
  apply Finset.sum_eq_zero
  intro t ht
  by_contra h
  exact he (hx.2.1 t ((hx.1 t).lt_of_ne (Ne.symm h)) e (mem_edgeTriangles.mp ht))

/-- The empirical edge law splits into a three-edge triangle marginal
and the unused capacity measure of a fractional packing. -/
theorem decompose_edgeLaw {χ : Coloring V} {c : Color}
    (w : Edge V → Weight) {x : Triangle V → ℝ} (ρ : ℝ≥0)
    (hx : IsFractionalPacking χ c x) :
    coloredEdgeLaw χ c w ρ = loaded (triangleLaw w x ρ) + missingLaw χ c w x ρ := by
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  rw [FiniteMeasure.toMeasure_add, integral_add_measure (f.integrable _) (f.integrable _),
    coloredEdgeLaw_integral, missingLaw_integral χ c w x ρ hx, loaded_integral,
    triangleLaw_integral _ _ _ hx.1]
  simp_rw [sum_trianglePoint]
  have h := weighted_incidence_swap x (fun e => f (w e))
  unfold triangleWeight at h
  rw [h, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  by_cases hc : χ e = c
  · simp only [if_pos hc]
    ring
  · simp [hc, load_eq_zero_off_color hx e hc]

theorem triangleLaw_mass (w : Edge V → Weight) (x : Triangle V → ℝ)
    (ρ : ℝ≥0) (hx : ∀ t, 0 ≤ x t) :
    ((triangleLaw w x ρ).mass : ℝ) = (ρ:ℝ)*packingMass x := by
  let τ := triangleLaw w x ρ
  have h : (∫ _ : Weights, (1:ℝ) ∂(τ : Measure Weights)) = (τ.mass : ℝ) := by
    rw [integral_const, smul_eq_mul, mul_one]
    unfold Measure.real
    rw [← FiniteMeasure.ennreal_mass (μ := τ)]
    exact ENNReal.coe_toReal _
  rw [← h, triangleLaw_integral _ _ _ hx]
  simp [packingMass]

/-- The two nonnegative measure slack integrals add to the ordinary
finite LP deficit, in the same normalization. -/
theorem slack_integrals_eq_deficit {χ : Coloring V} {c : Color}
    (w : Edge V → Weight) {x : Triangle V → ℝ} (ρ : ℝ≥0)
    (hx : IsFractionalPacking χ c x) (hw : IsFractionalCover χ c (fun e => (w e:ℝ))) :
    (∫ a : Weight, (a:ℝ) ∂(missingLaw χ c w x ρ : Measure Weight)) +
      (∫ a : Weights, |wSum a-1| ∂(triangleLaw w x ρ : Measure Weights)) =
      (ρ:ℝ)*(coverMass (fun e => (w e:ℝ))-packingMass x) := by
  rw [missingLaw_integral χ c w x ρ hx, triangleLaw_integral _ _ _ hx.1, ← mul_add,
    gap_eq_edgeSlack_add_triangleSlack]
  congr 1
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro e _
    by_cases he : χ e = c
    · simp [he,mul_comm]
    · simp [he, hw.2.1 e he]
  · apply Finset.sum_congr rfl
    intro t _
    have hsum : wSum (trianglePoint w t) = triangleWeight (fun e => (w e:ℝ)) t :=
      sum_trianglePoint w t (fun a => (a:ℝ))
    rw [hsum]
    rcases (hx.1 t).eq_or_lt with he | he
    · simp [← he]
    · have h : 1 ≤ triangleWeight (fun e => (w e:ℝ)) t := hw.2.2 t (hx.2.1 t he)
      rw [abs_of_nonneg (sub_nonneg.mpr h)]

#print axioms decompose_edgeLaw
#print axioms triangleLaw_mass
#print axioms slack_integrals_eq_deficit

end Jacobson.EffectiveSupport.CompactPacking

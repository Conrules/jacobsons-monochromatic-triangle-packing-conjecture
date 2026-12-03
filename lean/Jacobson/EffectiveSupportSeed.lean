import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

namespace Jacobson.EffectiveSupport.Sampling

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

noncomputable abbrev seedLaw (I : Type*) [Fintype I] : Measure (I → Ω) :=
  Measure.pi (fun _ : I => μ)

/-- A finite list of distinct independent seed coordinates has the
corresponding product law, even when other seeds are unused. -/
theorem select_coordinates {I J : Type*} [Fintype I] [Fintype J]
    (e : J → I) (hinj : Function.Injective e) :
    MeasurePreserving (fun (x : I → Ω) j => x (e j)) (seedLaw μ I) (seedLaw μ J) := by
  classical
  have hind : iIndepFun (fun (i : I) (x : I → Ω) => x i) (seedLaw μ I) := by
    simpa only [id_eq] using
      (iIndepFun_pi (μ := fun _ : I => μ) (X := fun _ => id) (fun _ => aemeasurable_id))
  refine ⟨measurable_pi_lambda _ fun j => measurable_pi_apply (e j), ?_⟩
  have hmap := (hind.precomp hinj).map_fun_eq_pi_map
    (fun j => (measurable_pi_apply (e j)).aemeasurable)
  rw [hmap]
  congr 1
  funext j
  exact (measurePreserving_eval (fun _ : I => μ) (e j)).map_eq

theorem integral_selected_coordinates {I J : Type*} [Fintype I] [Fintype J]
    (e : J → I) (hinj : Function.Injective e) (g : (J → Ω) → ℝ) (hg : Measurable g) :
    (∫ x : I → Ω, g (fun j => x (e j)) ∂seedLaw μ I) = ∫ x, g x ∂seedLaw μ J := by
  have hp := select_coordinates μ e hinj
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable]

/-- Functions using disjoint sets of independent seeds factor in their
joint product integral. -/
theorem integral_disjoint_coordinates {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (e : J → I) (f : K → I) (he : Function.Injective e) (hf : Function.Injective f)
    (hdisjoint : ∀ j k, e j ≠ f k) (g : (J → Ω) → ℝ) (h : (K → Ω) → ℝ)
    (hg : Measurable g) (hh : Measurable h) :
    (∫ x : I → Ω, g (fun j => x (e j)) * h (fun k => x (f k)) ∂seedLaw μ I) =
      (∫ x, g x ∂seedLaw μ J) * ∫ x, h x ∂seedLaw μ K := by
  let both : J ⊕ K → I := Sum.elim e f
  have hinj : Function.Injective both := by
    intro a b hEq
    cases a with
    | inl j =>
      cases b with
      | inl j' => exact congrArg Sum.inl (he hEq)
      | inr k => exact (hdisjoint j k hEq).elim
    | inr k =>
      cases b with
      | inl j => exact (hdisjoint j k hEq.symm).elim
      | inr k' => exact congrArg Sum.inr (hf hEq)
  let split := MeasurableEquiv.sumPiEquivProdPi (fun _ : J ⊕ K => Ω)
  have hsplit : MeasurePreserving split (seedLaw μ (J ⊕ K))
      ((seedLaw μ J).prod (seedLaw μ K)) := measurePreserving_sumPiEquivProdPi _
  have hp := hsplit.comp (select_coordinates μ both hinj)
  have hm : Measurable (fun p : (J → Ω) × (K → Ω) => g p.1*h p.2) :=
    (hg.comp measurable_fst).mul (hh.comp measurable_snd)
  calc
    _ = ∫ p : (J → Ω) × (K → Ω), g p.1 * h p.2 ∂(seedLaw μ J).prod (seedLaw μ K) := by
      rw [← hp.map_eq]
      exact (integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable).symm
    _ = _ := integral_prod_mul g h

#print axioms select_coordinates
#print axioms integral_disjoint_coordinates

end Jacobson.EffectiveSupport.Sampling

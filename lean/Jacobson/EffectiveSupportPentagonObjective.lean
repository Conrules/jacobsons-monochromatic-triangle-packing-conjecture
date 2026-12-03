import Jacobson.EffectiveSupportFiniteLightRoot
import Jacobson.CertificateVarianceObjective

namespace Jacobson.MomentLimit

open MeasureTheory FlagSampling
open EffectiveSupport.Sampling Certificate.Sampling Certificate.LightPentagon
open scoped BigOperators

/-- A finite product sample has exactly the product of the original
finite vertex probabilities, including repeated vertex draws. -/
theorem integral_finite_seed_sample (S : Example) [MeasurableSpace S.V]
    [MeasurableSingletonClass S.V] {I : Type} [Fintype I] [DecidableEq I] (f : (I → S.V) → ℝ) :
    (∫ a, f a ∂seedLaw S.model.seedMeasure I) = expect (sampleMass (I := I) S) f := by
  classical
  have hA : Integrable f (seedLaw S.model.seedMeasure I) := .of_finite
  rw [integral_fintype hA]
  unfold FlagSampling.expect
  apply Finset.sum_congr rfl
  intro a _
  have hμ (x : S.V) : S.model.seedMeasure {x} = ENNReal.ofReal (S.model.vertexMass x) := by
    unfold FiniteModel.seedMeasure
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton x)]
    simp only [FiniteModel.vertexPMF,PMF.ofFintype_apply]
  simp only [Measure.real,Measure.pi_singleton,hμ,ENNReal.toReal_prod,
    ENNReal.toReal_ofReal (S.model.vertexMass_nonneg _),sampleMass,smul_eq_mul]

def omissionSlots (omitted : Fin 6) (i : Fin 5) : Slot :=
  Fin.castLE (by decide : 6 ≤ 21) (omitted.succAbove i)

theorem omissionSlots_injective (omitted : Fin 6) : Function.Injective (omissionSlots omitted) :=
  (Fin.castLE_injective (by decide : 6 ≤ 21)).comp Fin.succAbove_right_injective

theorem integral_one_omission (S : Example) [MeasurableSpace S.V]
    [MeasurableSingletonClass S.V] (omitted : Fin 6) (f : (Fin 5 → S.V) → ℝ) :
    (∫ u : Slot → S.V, f (fun i => u (omissionSlots omitted i)) ∂seedLaw S.model.seedMeasure Slot) =
      expect (sampleMass S) f := by
  rw [integral_selected_coordinates S.model.seedMeasure (omissionSlots omitted)
    (omissionSlots_injective omitted) f (measurable_of_countable _)]
  exact integral_finite_seed_sample S f

/-- The sample average over the six ways to omit a vertex has the
ordinary five-draw mean. This is the factor of six in the raw
weighted-pentagon certificate. -/
theorem integral_six_omission_average (S : Example) [MeasurableSpace S.V]
    [MeasurableSingletonClass S.V] (f : (Fin 5 → S.V) → ℝ) :
    (∫ u : Slot → S.V, (∑ j : Fin 6, f (fun i => u (omissionSlots j i)))/6
      ∂seedLaw S.model.seedMeasure Slot) = expect (sampleMass S) f := by
  have hi (j : Fin 6) : Integrable (fun u : Slot → S.V => f (fun i => u (omissionSlots j i)))
      (seedLaw S.model.seedMeasure Slot) := .of_finite
  simp only [div_eq_mul_inv,integral_mul_const,integral_finsetSum _ (fun j _ => hi j),
    integral_one_omission,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem integral_light_omission_average (S : Example) [MeasurableSpace S.V]
    [MeasurableSingletonClass S.V] (threshold : ℝ) :
    (∫ u : Slot → S.V, (∑ j : Fin 6, let a := fun i => u (omissionSlots j i)
      scoreAt threshold (S.model.pentagonBit a) (S.model.pentagonTupleWeight a))/6
      ∂seedLaw S.model.seedMeasure Slot) = S.meanPentagonScore threshold :=
  integral_six_omission_average S
    (fun a => scoreAt threshold (S.model.pentagonBit a) (S.model.pentagonTupleWeight a))

theorem integral_pentagon_factor_omission_average (S : Example) [MeasurableSpace S.V]
    [MeasurableSingletonClass S.V] :
    (∫ u : Slot → S.V, (∑ j : Fin 6, let a := fun i => u (omissionSlots j i)
      scoreFactor (S.model.pentagonBit a) (S.model.pentagonTupleWeight a))/6
      ∂seedLaw S.model.seedMeasure Slot) = S.meanPentagonFactor :=
  integral_six_omission_average S (fun a =>
    scoreFactor (S.model.pentagonBit a) (S.model.pentagonTupleWeight a))

theorem pentagonBit_eq_degree_test (S : Example) (a : Fin 5 → S.V) :
    S.model.pentagonBit a =
      decide (EffectiveSupport.redRegularFive (fun i j => FiniteModel.asBool (S.model.color (a i) (a j)))) := by
  have he := EffectiveSupport.pentagon_pattern_iff_regular
    (fun i j => FiniteModel.asBool (S.model.color (a i) (a j)))
    (fun i j => congrArg FiniteModel.asBool (S.model.color_symm (a i) (a j)))
  have hp := (S.model.pentagonBit_true a).trans he
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using hp

#print axioms integral_six_omission_average
#print axioms integral_light_omission_average
#print axioms pentagonBit_eq_degree_test

end Jacobson.MomentLimit

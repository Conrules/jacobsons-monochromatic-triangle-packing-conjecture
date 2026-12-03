import Jacobson.CappedSampler
import Jacobson.EffectiveSupportFiniteFloor

namespace Jacobson

open MeasureTheory
open EffectiveSupport EffectiveSupport.Sampling
open WeightLimits

namespace FiniteModel

variable {V : Type} [Fintype V]

private theorem asBool_eq (a : Color) (c : Bool) : asBool a = c ↔ a = fromBool c := by
  cases a <;> cases c <;> decide

private theorem sample_pair_integral [MeasurableSpace V] [MeasurableSingletonClass V]
    (M : FiniteModel V) (f : V → V → ℝ) :
    (∫ x : Fin 3 → V, f (x 0) (x 1) ∂seedLaw M.seedMeasure (Fin 3)) = M.meanEdge f := by
  let g (u : Fin 2 → V) := f (u 0) (u 1)
  let F (p : V × V) := f p.1 p.2
  change (∫ x : Fin 3 → V, g (fun i : Fin 2 => x i.castSucc) ∂seedLaw M.seedMeasure (Fin 3)) = _
  rw [integral_selected_coordinates M.seedMeasure Fin.castSucc (Fin.castSucc_injective 2) g
    (measurable_of_countable g)]
  calc
    _ = ∫ p, F p ∂M.seedMeasure.prod M.seedMeasure :=
      (measurePreserving_piFinTwo (fun _ : Fin 2 => M.seedMeasure)).integral_comp' F
    _ = ∫ x, ∫ y, f x y ∂M.seedMeasure ∂M.seedMeasure := integral_prod F .of_finite
    _ = _ := by simp_rw [integral_seedMeasure]; rfl

theorem integral_pair_sample [MeasurableSpace V] [MeasurableSingletonClass V]
    (M : FiniteModel V) (f : V → V → ℝ) :
    (∫ x : Fin 3 → V, f (x 0) (x 1) ∂seedLaw M.seedMeasure (Fin 3)) = M.meanEdge f :=
  M.sample_pair_integral f

/-- The two compact edge-weight laws of a finite probability model.
Here the finite type has the discrete measurable structure. -/
noncomputable def compactColorLaw (M : FiniteModel V) (c : Bool) : FiniteMeasure Weight :=
  letI : MeasurableSpace V := ⊤
  letI : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  M.sampler_feasible.compactColorWeightLaw c

theorem compactColorLaw_mass_le_one (M : FiniteModel V) (c : Bool) :
    ((M.compactColorLaw c).mass : ℝ) ≤ 1 := by
  let : MeasurableSpace V := ⊤
  let : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  exact M.sampler_feasible.compactColorWeightLaw_mass_le_one c

theorem compactColorLaw_integral (M : FiniteModel V) (c : Bool) (f : ℝ → ℝ)
    (hf : Measurable f) :
    (∫ x, f x ∂Compact.edgeMeasure (M.compactColorLaw c)) =
      M.meanEdge (fun x y => if M.color x y = fromBool c then f (M.weight x y) else 0) := by
  let : MeasurableSpace V := ⊤
  let : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  change (∫ x, f x ∂Compact.edgeMeasure (M.sampler_feasible.compactColorWeightLaw c)) = _
  rw [M.sampler_feasible.compactColorWeightLaw_pushforward]
  let S : Set (Fin 3 → V) := {x | M.sampler.color (tripleSeed x) = c}
  have hs : MeasurableSet S := (Set.to_countable S).measurableSet
  have hm : Measurable (fun x : Fin 3 → V => M.sampler.weight (tripleSeed x)) :=
    measurable_of_countable _
  unfold colorWeightLaw
  change (∫ x, f x ∂Measure.map (fun x : Fin 3 → V => M.sampler.weight (tripleSeed x))
    ((seedLaw M.seedMeasure (Fin 3)).restrict S)) = _
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable, ← integral_indicator hs,
    ← M.sample_pair_integral]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hc : M.color (x 0) (x 1) = fromBool c
  · have ha : x ∈ S := (asBool_eq _ _).2 hc
    rw [Set.indicator_of_mem ha, if_pos hc]
    rfl
  · have ha : x ∉ S := fun h => hc ((asBool_eq _ _).1 h)
    rw [Set.indicator_of_notMem ha, if_neg hc]

theorem compactColorLaw_firstMoment (M : FiniteModel V) (c : Bool) :
    (∫ w : Weight, (w:ℝ) ∂(M.compactColorLaw c : Measure Weight)) = M.fee (fromBool c) := by
  have h := M.compactColorLaw_integral c id measurable_id
  rw [edgeMeasure_integral _ id measurable_id] at h
  exact h

/-- Ordered-pair variance on the same finite model, with both colors included. -/
noncomputable def weightVariance (M : FiniteModel V) : ℝ :=
  M.meanEdge (fun x y => variance (M.weight x y))

theorem compactColorLaw_variance (M : FiniteModel V) :
    lawVariance M.compactColorLaw = M.weightVariance := by
  have hm : Measurable variance := TightWeights.measurable_variance measurable_id
  unfold lawVariance weightVariance
  rw [M.compactColorLaw_integral false variance hm,M.compactColorLaw_integral true variance hm]
  have hadd (f g : V → ℝ) : FlagSampling.expect M.vertexMass f + FlagSampling.expect M.vertexMass g =
      FlagSampling.expect M.vertexMass (fun v => f v + g v) := by
    simp only [FlagSampling.expect, mul_add, Finset.sum_add_distrib]
  simp only [meanEdge,hadd,fromBool]
  apply congrArg (FlagSampling.expect M.vertexMass)
  funext x
  apply congrArg (FlagSampling.expect M.vertexMass)
  funext y
  cases M.color x y <;> simp

theorem exists_capped_moment_sample (M : FiniteModel V) {q : ℝ}
    (hq : q < 1) (hcap : CappedReduction.EdgeCapped M q)
    {N : ℕ} (hN : 0 < N) (m : ℕ) :
    ∃ G : FiniteCover (Fin N),
      (∀ u v, u ≠ v → G.color u v = true → G.weight u v ≤ q/(1-q)) ∧
      ∀ (c : Bool) (k : Fin (m+1)), abs (
        (∫ w : Weight, (w:ℝ)^(k:ℕ) ∂(FiniteCoverStatistics.empiricalLaw G c : Measure Weight)) -
        (∫ w : Weight, (w:ℝ)^(k:ℕ) ∂(M.compactColorLaw c : Measure Weight))) ≤
          √(16*(m+1)/(N:ℝ))+loopDensity (Fin N) := by
  let : MeasurableSpace V := ⊤
  let : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let P := CappedReduction.sampler_feasible_of_edgeCapped M hq hcap
  have he (c : Bool) : P.compactColorWeightLaw c = M.compactColorLaw c := rfl
  simpa only [Fintype.card_fin,he] using P.exists_moment_sample (V := Fin N) m

#print axioms compactColorLaw_firstMoment
#print axioms compactColorLaw_variance
#print axioms exists_capped_moment_sample

end FiniteModel

end Jacobson

import Jacobson.EffectiveSupportLightObjectiveFeeRows
import Jacobson.EffectiveSupportPentagonOrbit
import Jacobson.CertificateUniversalLowerSemantics
import Jacobson.CertificateConsequences

/-! Exact objective and fee contributions of the light pentagon certificate. -/
namespace Jacobson.Certificate.LightPentagon.SourceRows

open Orbits Local Sampling Relabeling MeasureTheory
open Jacobson.MomentLimit Jacobson.EffectiveSupport.Sampling
open scoped BigOperators

noncomputable local instance lightInputClasses : Fintype HostClass := Fintype.ofFinite _

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

private theorem objective_masks : objectiveRows.map RawHost.mask = UniversalLower.hostCatalogue.masks := by
  decide

private theorem fee_masks : feeRows.map RawHost.mask = UniversalLower.hostCatalogue.masks := by decide

private theorem bounded_lookup (L : List Int) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i : ℕ, |(L[i]?.getD 0 : ℝ)| ≤ B := by
  induction L with
  | nil => exact ⟨0,le_rfl,fun _ => by simp⟩
  | cons a L ih =>
    obtain ⟨B,hB,h⟩ := ih
    refine ⟨|(a:ℝ)|+B,add_nonneg (abs_nonneg _) hB,fun i => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.getD_some]
      linarith only [hB]
    | succ j =>
      simp only [List.getElem?_cons_succ]
      linarith only [h j,abs_nonneg (a:ℝ)]

private theorem fee_coeff_bounded (c : Bool) : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, |(feeCoeff i c:ℝ)| ≤ B := by
  obtain ⟨B,hB,h⟩ := bounded_lookup feeSourceWeights
  refine ⟨B+B,add_nonneg hB hB,fun i => ?_⟩
  unfold feeCoeff
  rw [Int.cast_sub]
  exact (abs_sub _ _).trans (add_le_add (h _) (h _))

private theorem evaluate_scaled (value : MomentFunction) (mask : Nat) (c : Int) (p : SparsePolynomial) :
    evaluateHostPolynomial value mask (scalePolynomial c p) = (c:ℝ)*evaluateHostPolynomial value mask p := by
  induction p with
  | nil => simp [evaluateHostPolynomial,scalePolynomial]
  | cons a L ih =>
    obtain ⟨m,n⟩ := a
    simp only [evaluateHostPolynomial,scalePolynomial,List.map_cons,List.sum_cons,Int.cast_mul] at ih ⊢
    rw [ih]
    ring

theorem actual_light_objective (S : Example) [MeasurableSpace S.V] [MeasurableSingletonClass S.V] :
    (objectiveRows.map (fun r => r.rawValue
      (coordinateMoment (classMoment S.model.sampler S.model.seedMeasure)))).sum =
      (objectiveScale:ℝ)*S.meanPentagonScore (1/10) := by
  let v := coordinateMoment (classMoment S.model.sampler S.model.seedMeasure)
  let f (m : ℕ) := evaluateHostPolynomial v m (lightPentagonPolynomial m)
  have he (r : RawHost) (hr : r ∈ objectiveRows) : r.rawValue v = (1000000000000000000:ℝ)*f r.mask := by
    rw [rawValue_eq_polynomial,evaluate_classMoment_eq_of_eval r.mask _ _ (objective_polynomial r hr),
      evaluate_scaled]
    rfl
  change (objectiveRows.map (fun r => r.rawValue v)).sum = _
  rw [List.map_congr_left he]
  have hScale : (objectiveRows.map (fun r => (1000000000000000000:ℝ)*f r.mask)).sum =
      (1000000000000000000:ℝ)*((objectiveRows.map RawHost.mask).map f).sum := by
    rw [List.map_map]
    rw [← List.sum_map_mul_left]
    rfl
  rw [hScale,objective_masks,UniversalLower.hostCatalogue.sum_representatives]
  have h := class_light_total S UniversalLower.hostCatalogue.representativeMask UniversalLower.hostCatalogue.rep_valid
  change (∑ a, f (UniversalLower.hostCatalogue.representativeMask a)) = _ at h
  rw [h]
  norm_num [objectiveScale]
  ring

theorem actual_light_fee_zero (S : Example) [MeasurableSpace S.V] [MeasurableSingletonClass S.V]
    (hFee : ∀ c, S.model.fee c = 1/10) :
    (feeRows.map (fun r => r.rawValue
      (coordinateMoment (classMoment S.model.sampler S.model.seedMeasure)))).sum = 0 := by
  let v := coordinateMoment (classMoment S.model.sampler S.model.seedMeasure)
  let f (m : ℕ) := evaluateHostPolynomial v m (Cost.hostPolynomial Cost.UniversalLower.table feeCoeff 1 10 m)
  have he (r : RawHost) (hr : r ∈ feeRows) : r.rawValue v = f r.mask := by
    rw [rawValue_eq_polynomial]
    exact evaluate_classMoment_eq_of_eval r.mask _ _ (fee_polynomial r hr)
  change (feeRows.map (fun r => r.rawValue v)).sum = _
  rw [List.map_congr_left he]
  change (feeRows.map (f ∘ RawHost.mask)).sum = 0
  rw [← List.map_map,fee_masks,UniversalLower.hostCatalogue.sum_representatives]
  apply Cost.UniversalLower.class_fee_total_zero_with feeCoeff 1 10 S.model.sampler_feasible
    _ UniversalLower.hostCatalogue.rep_valid fee_coeff_bounded _ .of_finite .of_finite
  intro c
  rw [S.model.sampler_edge_fee,hFee]
  norm_num

#print axioms actual_light_objective
#print axioms actual_light_fee_zero

end Jacobson.Certificate.LightPentagon.SourceRows

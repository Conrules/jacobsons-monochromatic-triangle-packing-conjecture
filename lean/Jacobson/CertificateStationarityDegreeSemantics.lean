import Jacobson.CertificateStationarityDegreeSampling
import Jacobson.CertificateStationarityDegreeRows
import Jacobson.CertificateScaledVariance

/-! Transport the degree tests to the actual six-vertex host moments.
The numerical input is the row-wise equality supplied by the packed checks. -/
namespace Jacobson.Certificate.Stationarity.Degree

open Orbits Local Sampling StationaryDegree MomentLimit MeasureTheory Relabeling
open EffectiveSupport.Sampling

theorem atPose_eq_relabelPolynomial (data : Tables) (mask : Nat) (pose : Transport) :
    atPose data mask pose.edges =
      Flags.relabelPolynomial pose (labelled data (Cost.extractMask mask pose.edges.toList)) := by
  unfold atPose RootNumerics.relabel Flags.relabelPolynomial Transport.relabelMonomial
  simp only [Flags.sortEdges_eq]
  rfl

theorem oriented_eq_labelledHostPolynomial (mask : Nat) :
    oriented mask = labelledHostPolynomial (labelled tables) mask := by
  simp only [oriented, Flags.poseEdges, List.flatMap_map,
    labelledHostPolynomial, atPose_eq_relabelPolynomial]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem degreeRows_masks :
    degreeRows.toList.map RawHost.mask = UniversalLower.hostCatalogue.masks := by
  decide +kernel

/-- The equality given by `value_of_checked` at every host row. -/
def ExactRows : Prop :=
  ∀ host ∈ degreeRows.toList, ∀ weight : Nat → ℝ,
    24 * polynomialValue weight (rawHostPolynomial host) =
      polynomialValue weight (oriented host.mask)

theorem scaled_raw_value {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (M : FiniteModel V) (host : RawHost)
    (exactRow : ∀ weight : Nat → ℝ, 24 * polynomialValue weight (rawHostPolynomial host) =
      polynomialValue weight (oriented host.mask)) :
    24 * host.rawValue (coordinateMoment (classMoment M.sampler M.seedMeasure)) =
      evaluateHostPolynomial (coordinateMoment (classMoment M.sampler M.seedMeasure))
        host.mask (labelledHostPolynomial (labelled tables) host.mask) := by
  have coeff (weight : Nat → ℝ) :
      polynomialValue weight (scalePolynomial 24 (rawHostPolynomial host)) =
        polynomialValue weight (labelledHostPolynomial (labelled tables) host.mask) := by
    simpa only [polynomialValue_scale, Int.cast_ofNat, ← oriented_eq_labelledHostPolynomial] using
      exactRow weight
  have h := evaluate_classMoment_eq_of_eval (K := M.sampler) (μ := M.seedMeasure)
    host.mask _ _ coeff
  simpa only [evaluate_scaled_polynomial, Int.cast_ofNat, rawValue_eq_polynomial] using h

theorem degreeRows_actual_labelled_sum {V : Type} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (M : FiniteModel V) (rows : ExactRows) :
    (degreeRows.toList.map fun host =>
      host.rawValue (coordinateMoment (classMoment M.sampler M.seedMeasure))).sum =
      15 * ((∫ u, labelledTest M.sampler (labelled tables) u ∂seedLaw M.seedMeasure Slot) +
        (∫ u, labelledTest M.sampler.swap (labelled tables) u ∂seedLaw M.seedMeasure Slot)) := by
  let moments := coordinateMoment (classMoment M.sampler M.seedMeasure)
  let f (mask : Nat) :=
    evaluateHostPolynomial moments mask (labelledHostPolynomial (labelled tables) mask)
  have pointwise : (degreeRows.toList.map fun host => 24 * host.rawValue moments) =
      (degreeRows.toList.map RawHost.mask).map f := by
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro host member
    exact scaled_raw_value M host (rows host member)
  have sum_eq : 24 * (degreeRows.toList.map fun host => host.rawValue moments).sum =
      (UniversalLower.hostCatalogue.masks.map f).sum := by
    rw [← List.sum_map_mul_left]
    change (degreeRows.toList.map fun host => 24 * host.rawValue moments).sum = _
    rw [pointwise, degreeRows_masks]
  have integrate := labelledHostPolynomial_finite_sum
    M UniversalLower.hostCatalogue (labelled tables) (labelled_legal tables)
  change (UniversalLower.hostCatalogue.masks.map f).sum = _ at integrate
  rw [integrate] at sum_eq
  change (degreeRows.toList.map fun host => host.rawValue moments).sum = _
  simp only [seedLaw]
  linarith only [sum_eq]

private theorem degree_exchange {r b : ℝ} (h : CertificateRows r b) : CertificateRows b r := by
  have sign : (b-r)^2 = (r-b)^2 := by ring
  simpa only [CertificateRows, add_comm b r, sign] using h

theorem degreeRows_actual_nonpositive (S : Example)
    [MeasurableSpace S.V] [MeasurableSingletonClass S.V] (rows : ExactRows)
    (hRows : ∀ x, 0 < S.model.vertexMass x →
      CertificateRows (S.model.rowFee .red x) (S.model.rowFee .blue x)) :
    (degreeRows.toList.map fun host =>
      host.rawValue (coordinateMoment (classMoment S.model.sampler S.model.seedMeasure))).sum ≤ 0 := by
  let swapped : Example := ⟨S.V, S.finite, S.model.swapColors⟩
  have hSwap : ∀ x : swapped.V, 0 < swapped.model.vertexMass x →
      CertificateRows (swapped.model.rowFee .red x) (swapped.model.rowFee .blue x) := by
    intro x positive
    change CertificateRows (S.model.swapColors.rowFee .red x)
      (S.model.swapColors.rowFee .blue x)
    simpa only [FiniteModel.swapColors_rowFee, FiniteModel.other] using
      degree_exchange (hRows x positive)
  have swapped_integral := labelled_integral_nonpositive swapped tables hSwap
  change (∫ u, labelledTest S.model.swapColors.sampler (labelled tables) u
    ∂seedLaw S.model.seedMeasure Slot) ≤ 0 at swapped_integral
  rw [sampler_exchange] at swapped_integral
  rw [degreeRows_actual_labelled_sum S.model rows]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (add_nonpos (labelled_integral_nonpositive S tables hRows) swapped_integral)

#print axioms degreeRows_actual_labelled_sum
#print axioms degreeRows_actual_nonpositive

end Jacobson.Certificate.Stationarity.Degree

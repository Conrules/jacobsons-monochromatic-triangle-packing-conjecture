import Jacobson.CertificateStationarityFeeRows
import Jacobson.CertificateStationarityFeeSource
import Jacobson.CertificateSignedFeeClosure
import Jacobson.CertificateStationarityTuran

/-! The signed and global parts of the stationarity certificate have
their expected values on the same model with both fees equal to one tenth. -/
namespace Jacobson.Certificate.Stationarity.SourceRows

open Orbits Local Sampling Relabeling MeasureTheory

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

theorem fee_source_exact : FeeSource.rows = feeRows := by rfl

private theorem fee_masks : feeRows.map RawHost.mask = UniversalLower.hostCatalogue.masks := by
  decide +kernel

theorem actual_fee_rows_zero {V : Type} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (M : FiniteModel V)
    (hFee : ∀ c, M.fee c = 1/10) :
    (feeRows.map (fun r => r.rawValue
      (coordinateMoment (classMoment M.sampler M.seedMeasure)))).sum = 0 := by
  let v := coordinateMoment (classMoment M.sampler M.seedMeasure)
  let f (m : ℕ) := evaluateHostPolynomial v m
    (Cost.hostPolynomial Cost.UniversalLower.table feeCoeff 1 10 m)
  have he (r : RawHost) (hr : r ∈ feeRows) : r.rawValue v = f r.mask := by
    rw [rawValue_eq_polynomial]
    exact evaluate_classMoment_eq_of_eval r.mask _ _ (fee_polynomial r hr)
  change (feeRows.map (fun r => r.rawValue v)).sum = 0
  rw [List.map_congr_left he]
  change (feeRows.map (f ∘ RawHost.mask)).sum = 0
  rw [← List.map_map,fee_masks]
  exact actual_signed_fee_zero feeSourceWeights M hFee

#print axioms fee_source_exact
#print axioms actual_fee_rows_zero
#print axioms actual_turan_rows_nonpositive

end Jacobson.Certificate.Stationarity.SourceRows

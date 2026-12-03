import Jacobson.CertificateUniversalVarianceFeeRows
import Jacobson.CertificateUniversalVarianceFeePolynomial

namespace Jacobson.Certificate.UniversalVariance.SourceRows

open Orbits Local Sampling Relabeling MeasureTheory

set_option maxRecDepth 32768

private theorem fee_masks : feeRows.map RawHost.mask = UniversalLower.hostCatalogue.masks := by decide

/-- The checked raw signed fee rows vanish on a single actual model when
the two fees are both fixed at one tenth. -/
theorem actual_variance_fee_zero {V : Type} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (M : FiniteModel V)
    (hFee : ∀ c, M.fee c = 1/10) :
    (feeRows.map (fun r => r.rawValue
      (coordinateMoment (classMoment M.sampler M.seedMeasure)))).sum = 0 := by
  let v := coordinateMoment (classMoment M.sampler M.seedMeasure)
  let f (m : ℕ) := evaluateHostPolynomial v m (Cost.hostPolynomial Cost.UniversalLower.table feeCoeff 1 10 m)
  have he (r : RawHost) (hr : r ∈ feeRows) : r.rawValue v = f r.mask := by
    rw [rawValue_eq_polynomial]
    exact evaluate_classMoment_eq_of_eval r.mask _ _ (fee_polynomial r hr)
  change (feeRows.map (fun r => r.rawValue v)).sum = 0
  rw [List.map_congr_left he]
  change (feeRows.map (f ∘ RawHost.mask)).sum = 0
  rw [← List.map_map, fee_masks]
  exact actual_fee_polynomial_zero M hFee

#print axioms actual_variance_fee_zero

end Jacobson.Certificate.UniversalVariance.SourceRows

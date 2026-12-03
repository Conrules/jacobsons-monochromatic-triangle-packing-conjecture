import Jacobson.CertificateUniversalVarianceTuran

namespace Jacobson.Certificate.Stationarity.SourceRows

open Orbits Local Sampling Relabeling MeasureTheory

def turanMultiplier : ℤ :=
  19264724895676260109050512793255464368695184992708500824077708614918193058299761548300250349109062810445168292669685765625

def turanRow : ℕ → RawHost := UniversalVariance.turanRowWith turanMultiplier

theorem actual_turan_rows_nonpositive {V : Type} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (M : FiniteModel V)
    (hFee : ∀ c, M.fee c = 1/10) :
    let v := coordinateMoment (classMoment M.sampler M.seedMeasure)
    ((UniversalLower.hostCatalogue.masks.map turanRow).map fun r => r.rawValue v).sum ≤ 0 :=
  UniversalVariance.actual_turan_nonpositive_with M hFee turanMultiplier (by decide)

#print axioms actual_turan_rows_nonpositive

end Jacobson.Certificate.Stationarity.SourceRows

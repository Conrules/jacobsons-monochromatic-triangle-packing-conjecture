import Jacobson.StationarityIntegerAllowance.All
import Jacobson.CertificateRootRowSourceAllowance
import Jacobson.CertificateRootedSourceValues
import Jacobson.CertificateUniversalLowerSemantics

namespace Jacobson.Certificate.Stationarity.IntegerWitness

open Flags RootNumerics Orbits Local Sampling Relabeling MeasureTheory

private theorem source_masks : original.map RawHost.mask = UniversalLower.hostCatalogue.masks := by
  decide +kernel

/-- The frozen 156 row comparisons give this bound for every family realizing
their polynomials with a positive semidefinite Gram form. -/
theorem bound_of_valid_values (fx : List Flags.Family)
    (valid : ∀ f ∈ fx, f.factor.usesRootOnly f.scheme.size ∧
      FactorSound f.scheme f.rootMask f.factor ∧
      ∀ u, 0 ≤ PackedGram.matrixValue f.dimension f.values.toList u)
    (values : CheckedRootRows fx records) {V : Type} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (M : FiniteModel V) :
    let v := coordinateMoment (classMoment M.sampler M.seedMeasure)
    (SourceRows.rootedRows.toList.map fun r => r.rawValue v).sum ≤ (objectiveScale : ℝ)*(7/1000000 : ℝ) := by
  apply RootRowTolerance.actual_allowance M UniversalLower.hostCatalogue
    (d := denominator) (k := objectiveScale) (budget := budget)
    (by decide +kernel) (by decide +kernel) (7/1000000 : ℝ) _ original records fx
    source_masks source_rows_checked valid values.sound
  simpa only [mul_assoc] using allowance_bound

#print axioms bound_of_valid_values

end Jacobson.Certificate.Stationarity.IntegerWitness

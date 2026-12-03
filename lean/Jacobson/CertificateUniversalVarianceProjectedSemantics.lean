import Jacobson.CertificateUniversalVarianceProjectedBatches
import Jacobson.CertificateHostCatalogue

/-! The projected host coefficient blocks are exactly the projected
constraint sum on the moment table of one finite model. -/
namespace Jacobson.Certificate.UniversalVariance.ProjectedRows

open Orbits Local Sampling Relabeling MeasureTheory

def rawRows : List RawHost := indexed.map (fun pair => coefficientRow pair.1 pair.2)

theorem projected_raw_actual {V : Type} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (M : FiniteModel V) :
    let moments := coordinateMoment (classMoment M.sampler M.seedMeasure)
    (rawRows.map fun r => r.rawValue moments).sum =
      ProjectedWeights.weightedSum moments ProjectedWeights.UniversalVariance.assignments := by
  let moments := coordinateMoment (classMoment M.sampler M.seedMeasure)
  let f (i : ℕ) := evaluateHostPolynomial moments (hostMask i) (hostPolynomial i)
  have hp (row : ℕ × List Int) (hrow : row ∈ indexed) :
      (coefficientRow row.1 row.2).rawValue moments = f row.1 := by
    rw [rawValue_eq_polynomial]
    change evaluateHostPolynomial moments (hostMask row.1) (rawHostPolynomial (coefficientRow row.1 row.2)) = _
    exact evaluate_classMoment_eq_of_eval _ _ _ (fun w =>
      polynomialValue_eq_of_matchesFast w (List.all_eq_true.mp checked row hrow))
  have hm :
      (indexed.map fun x => (coefficientRow x.1 x.2).rawValue moments) =
        indexed.map (fun x => f x.1) :=
    List.map_congr_left hp
  change (rawRows.map fun r => r.rawValue moments).sum = _
  simp only [rawRows, List.map_map, Function.comp_def]
  rw [hm]
  change (indexed.map (f ∘ Prod.fst)).sum = _
  rw [← List.map_map, indices]
  exact all_hostPolynomial_values moments

end Jacobson.Certificate.UniversalVariance.ProjectedRows

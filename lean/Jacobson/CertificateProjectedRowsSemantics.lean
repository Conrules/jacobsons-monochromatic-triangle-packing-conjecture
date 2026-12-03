import Jacobson.CertificateProjectedRows
import Jacobson.CertificateHostCatalogue

/-! Connect checked coefficient rows to the projected constraint sum
on the moment table of one finite model. -/
namespace Jacobson.Certificate.ProjectedRows

open Orbits Local Sampling Relabeling MeasureTheory

def rawRows (indexed : List (ℕ × List Int)) : List RawHost :=
  indexed.map (fun pair => coefficientRow pair.1 pair.2)

theorem projected_raw_actual (assignments : List ProjectedWeights.Assignment)
    (indexed : List (ℕ × List Int))
    (assignments_checked : ProjectedWeights.check ProjectedWeights.catalog assignments = true)
    (checked : indexed.all (check assignments) = true)
    (indices : indexed.map Prod.fst = List.range ProjectedWeights.catalog.size)
    {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (M : FiniteModel V) :
    let moments := coordinateMoment (classMoment M.sampler M.seedMeasure)
    ((rawRows indexed).map fun r => r.rawValue moments).sum =
      ProjectedWeights.weightedSum moments assignments := by
  let moments := coordinateMoment (classMoment M.sampler M.seedMeasure)
  let f (i : ℕ) := evaluateHostPolynomial moments (hostMask i) (hostPolynomial assignments i)
  have hp (row : ℕ × List Int) (hrow : row ∈ indexed) :
      (coefficientRow row.1 row.2).rawValue moments = f row.1 := by
    rw [rawValue_eq_polynomial]
    change evaluateHostPolynomial moments (hostMask row.1)
      (rawHostPolynomial (coefficientRow row.1 row.2)) = _
    exact evaluate_classMoment_eq_of_eval _ _ _ (fun w =>
      polynomialValue_eq_of_matchesFast w (List.all_eq_true.mp checked row hrow))
  have hm :
      (indexed.map fun x => (coefficientRow x.1 x.2).rawValue moments) =
        indexed.map (fun x => f x.1) :=
    List.map_congr_left hp
  change ((rawRows indexed).map fun r => r.rawValue moments).sum = _
  simp only [rawRows, List.map_map, Function.comp_def]
  rw [hm]
  change (indexed.map (f ∘ Prod.fst)).sum = _
  rw [← List.map_map, indices]
  exact all_hostPolynomial_values assignments assignments_checked moments

end Jacobson.Certificate.ProjectedRows

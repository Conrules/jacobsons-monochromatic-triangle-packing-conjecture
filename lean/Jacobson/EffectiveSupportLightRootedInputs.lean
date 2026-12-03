import Jacobson.EffectiveSupportLightRootedRows
import Jacobson.EffectiveSupportLightRootedTransfer
import Jacobson.CertificateUniversalLowerSemantics
import Jacobson.CertificateRootedBlockSemantics

namespace Jacobson.Certificate.LightPentagon.SourceRows

open Flags Orbits Local Sampling Relabeling MeasureTheory
open Jacobson.MomentLimit

theorem rootedRows_masks : rootedRows.map RawHost.mask = UniversalLower.hostCatalogue.masks := by
  decide

/-- The pending proposition is a comparison of concrete integer data. -/
abbrev ExactRootedReconstruction : Prop :=
  RootedCoefficientsMatch rootedRows

/-- Equality of the rooted polynomials at every edge weighting is sufficient
for their integral sign on the actual finite model. -/
def ExactRootedPolynomialReconstruction : Prop :=
  ∀ host ∈ rootedRows, ∀ w : ℕ → ℝ,
    polynomialValue w (rawHostPolynomial host) =
      polynomialValue w (rootedHostPolynomialCompact rootedFamilies host.mask)

theorem exact_rooted_rows_actual_nonpositive_of_value (S : Example) [Nonempty S.V]
    [MeasurableSpace S.V] [MeasurableSingletonClass S.V]
    (matched : ExactRootedPolynomialReconstruction) :
    (rootedRows.map (fun r => r.rawValue
      (coordinateMoment (classMoment S.model.sampler S.model.seedMeasure)))).sum ≤ 0 :=
  rootedBlocks_actual_nonpositive_of_psd S.model UniversalLower.hostCatalogue rootedRows
    rootedFamilies rootedRows_masks rootedFamilies_valid
    (fun host hh w => (matched host hh w).trans (rootedHostPolynomialCompact_value _ _ _))

theorem exact_rooted_rows_actual_nonpositive (S : Example) [Nonempty S.V] [MeasurableSpace S.V]
    [MeasurableSingletonClass S.V] (matched : ExactRootedReconstruction) :
    (rootedRows.map (fun r => r.rawValue
      (coordinateMoment (classMoment S.model.sampler S.model.seedMeasure)))).sum ≤ 0 :=
  exact_rooted_rows_actual_nonpositive_of_value S
    (fun host hh w => polynomialValue_eq_of_matchesFast w (matched host hh))

#print axioms exact_rooted_rows_actual_nonpositive_of_value
#print axioms exact_rooted_rows_actual_nonpositive

end Jacobson.Certificate.LightPentagon.SourceRows

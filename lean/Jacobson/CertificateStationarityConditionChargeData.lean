import Jacobson.CertificateStationarityConditionChargeCore
import Jacobson.CertificateStationarityComponentRows
import Jacobson.CertificateStationarityDegreeRows
import Jacobson.CertificateStationarity
import Jacobson.CertificateUniversalLowerCatalog

/-! The exact numeric inputs for the box bound on the remaining conditional
rows. This module does not need the assembled Stationarity residual. -/
namespace Jacobson.Certificate.Stationarity.ConditionCharge

open Orbits

noncomputable def chargedRows : List RawHost :=
  remainder Degree.degreeRows.toList SourceRows.conditionRows.toList

def maskCheck (rows : List RawHost) (catalogue : List Nat) : Bool :=
  rows.all fun r => catalogue.contains r.mask

def SourceChecked : Prop :=
  splitCheck Degree.degreeRows.toList SourceRows.conditionRows.toList = true ∧
    maskCheck chargedRows UniversalLower.Catalog.representativeMasks = true ∧
    (chargedRows.map rowCharge).sum * 1000000000 ≤ objectiveScale

end Jacobson.Certificate.Stationarity.ConditionCharge

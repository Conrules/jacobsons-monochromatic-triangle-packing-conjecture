import Jacobson.CertificateStationarityGeometricModel
import Jacobson.StationarityIntegerDirect.Glue000
import Jacobson.StationarityIntegerDirect.Glue036
import Jacobson.StationarityIntegerDirect.Glue072
import Jacobson.StationarityIntegerDirect.Glue108
import Jacobson.StationarityIntegerDirect.Glue144
import Jacobson.CertificateStationarityFrozenRows

namespace Jacobson.Certificate.Stationarity.BlockRootBound

open RootNumerics Flags Orbits Local Sampling Relabeling MeasureTheory IntegerCosets
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private theorem join {fs : List Flags.Family} {xs ys : List RawHost}
    (left : CheckedRootRows fs xs) (right : CheckedRootRows fs ys) : CheckedRootRows fs (xs ++ ys) := by
  induction left with
  | nil => exact right
  | cons h _ ih => exact .cons h ih

private theorem block (xs : List RawHost)
    (checked : xs.all (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72)
      r.mask (rawHostPolynomial r)) = true) : CheckedRootRows CandidateMixedGram.families xs :=
  DirectCoset.checked_rows _ tables0 tables2 tables4 100 ((2:Int)^72) (by decide +kernel)
    (IntegerCosets.tables_split ▸ IntegerTables.bounded) GeometricRootBound.all_masks xs checked

private theorem part000 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records000 :=
  block IntegerWitness.records000 IntegerDirect.glueRows000

private theorem part006 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records006 :=
  block IntegerWitness.records006 IntegerDirect.glueRows006

private theorem part012 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records012 :=
  block IntegerWitness.records012 IntegerDirect.glueRows012

private theorem part018 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records018 :=
  block IntegerWitness.records018 IntegerDirect.glueRows018

private theorem part024 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records024 :=
  block IntegerWitness.records024 IntegerDirect.glueRows024

private theorem part030 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records030 :=
  block IntegerWitness.records030 IntegerDirect.glueRows030

private theorem part036 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records036 :=
  block IntegerWitness.records036 IntegerDirect.glueRows036

private theorem part042 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records042 :=
  block IntegerWitness.records042 IntegerDirect.glueRows042

private theorem part048 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records048 :=
  block IntegerWitness.records048 IntegerDirect.glueRows048

private theorem part054 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records054 :=
  block IntegerWitness.records054 IntegerDirect.glueRows054

private theorem part060 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records060 :=
  block IntegerWitness.records060 IntegerDirect.glueRows060

private theorem part066 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records066 :=
  block IntegerWitness.records066 IntegerDirect.glueRows066

private theorem part072 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records072 :=
  block IntegerWitness.records072 IntegerDirect.glueRows072

private theorem part078 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records078 :=
  block IntegerWitness.records078 IntegerDirect.glueRows078

private theorem part084 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records084 :=
  block IntegerWitness.records084 IntegerDirect.glueRows084

private theorem part090 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records090 :=
  block IntegerWitness.records090 IntegerDirect.glueRows090

private theorem part096 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records096 :=
  block IntegerWitness.records096 IntegerDirect.glueRows096

private theorem part102 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records102 :=
  block IntegerWitness.records102 IntegerDirect.glueRows102

private theorem part108 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records108 :=
  block IntegerWitness.records108 IntegerDirect.glueRows108

private theorem part114 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records114 :=
  block IntegerWitness.records114 IntegerDirect.glueRows114

private theorem part120 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records120 :=
  block IntegerWitness.records120 IntegerDirect.glueRows120

private theorem part126 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records126 :=
  block IntegerWitness.records126 IntegerDirect.glueRows126

private theorem part132 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records132 :=
  block IntegerWitness.records132 IntegerDirect.glueRows132

private theorem part138 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records138 :=
  block IntegerWitness.records138 IntegerDirect.glueRows138

private theorem part144 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records144 :=
  block IntegerWitness.records144 IntegerDirect.glueRows144

private theorem part150 : CheckedRootRows CandidateMixedGram.families IntegerWitness.records150 :=
  block IntegerWitness.records150 IntegerDirect.glueRows150

theorem all_values : CheckedRootRows CandidateMixedGram.families IntegerWitness.records := by
  let tail150 := part150
  let tail144 := join part144 tail150
  let tail138 := join part138 tail144
  let tail132 := join part132 tail138
  let tail126 := join part126 tail132
  let tail120 := join part120 tail126
  let tail114 := join part114 tail120
  let tail108 := join part108 tail114
  let tail102 := join part102 tail108
  let tail096 := join part096 tail102
  let tail090 := join part090 tail096
  let tail084 := join part084 tail090
  let tail078 := join part078 tail084
  let tail072 := join part072 tail078
  let tail066 := join part066 tail072
  let tail060 := join part060 tail066
  let tail054 := join part054 tail060
  let tail048 := join part048 tail054
  let tail042 := join part042 tail048
  let tail036 := join part036 tail042
  let tail030 := join part030 tail036
  let tail024 := join part024 tail030
  let tail018 := join part018 tail024
  let tail012 := join part012 tail018
  let tail006 := join part006 tail012
  let tail000 := join part000 tail006
  exact tail000

theorem root_bound {V : Type} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (M : FiniteModel V) :
    let v := coordinateMoment (classMoment M.sampler M.seedMeasure)
    (SourceRows.rootedRows.toList.map fun r => r.rawValue v).sum ≤ (objectiveScale : ℝ)*(7/1000000 : ℝ) :=
  IntegerWitness.bound_of_valid_values CandidateMixedGram.families CandidateMixedGram.families_valid all_values M

#check root_bound
end Jacobson.Certificate.Stationarity.BlockRootBound

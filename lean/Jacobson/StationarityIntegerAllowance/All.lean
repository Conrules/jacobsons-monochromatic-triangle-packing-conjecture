import Mathlib.Data.List.Forall2
import Jacobson.StationarityIntegerAllowance.Rows000
import Jacobson.StationarityIntegerAllowance.Rows006
import Jacobson.StationarityIntegerAllowance.Rows012
import Jacobson.StationarityIntegerAllowance.Rows018
import Jacobson.StationarityIntegerAllowance.Rows024
import Jacobson.StationarityIntegerAllowance.Rows030
import Jacobson.StationarityIntegerAllowance.Rows036
import Jacobson.StationarityIntegerAllowance.Rows042
import Jacobson.StationarityIntegerAllowance.Rows048
import Jacobson.StationarityIntegerAllowance.Rows054
import Jacobson.StationarityIntegerAllowance.Rows060
import Jacobson.StationarityIntegerAllowance.Rows066
import Jacobson.StationarityIntegerAllowance.Rows072
import Jacobson.StationarityIntegerAllowance.Rows078
import Jacobson.StationarityIntegerAllowance.Rows084
import Jacobson.StationarityIntegerAllowance.Rows090
import Jacobson.StationarityIntegerAllowance.Rows096
import Jacobson.StationarityIntegerAllowance.Rows102
import Jacobson.StationarityIntegerAllowance.Rows108
import Jacobson.StationarityIntegerAllowance.Rows114
import Jacobson.StationarityIntegerAllowance.Rows120
import Jacobson.StationarityIntegerAllowance.Rows126
import Jacobson.StationarityIntegerAllowance.Rows132
import Jacobson.StationarityIntegerAllowance.Rows138
import Jacobson.StationarityIntegerAllowance.Rows144
import Jacobson.StationarityIntegerAllowance.Rows150
namespace Jacobson.Certificate.Stationarity.IntegerWitness
open Orbits
set_option maxRecDepth 32768
set_option maxHeartbeats 0
noncomputable def records : List RawHost := records000 ++ records006 ++ records012 ++ records018 ++ records024 ++ records030 ++ records036 ++ records042 ++ records048 ++ records054 ++ records060 ++ records066 ++ records072 ++ records078 ++ records084 ++ records090 ++ records096 ++ records102 ++ records108 ++ records114 ++ records120 ++ records126 ++ records132 ++ records138 ++ records144 ++ records150
theorem source_rows_checked : List.Forall₂ (fun x y =>
    RootRowTolerance.rowCheck denominator objectiveScale budget x y = true) original records := by
  change List.Forall₂ _ (source000 ++ source006 ++ source012 ++ source018 ++ source024 ++ source030 ++ source036 ++ source042 ++ source048 ++ source054 ++ source060 ++ source066 ++ source072 ++ source078 ++ source084 ++ source090 ++ source096 ++ source102 ++ source108 ++ source114 ++ source120 ++ source126 ++ source132 ++ source138 ++ source144 ++ source150) _
  exact List.rel_append checked000 (List.rel_append checked006 (List.rel_append checked012 (List.rel_append checked018 (List.rel_append checked024 (List.rel_append checked030 (List.rel_append checked036 (List.rel_append checked042 (List.rel_append checked048 (List.rel_append checked054 (List.rel_append checked060 (List.rel_append checked066 (List.rel_append checked072 (List.rel_append checked078 (List.rel_append checked084 (List.rel_append checked090 (List.rel_append checked096 (List.rel_append checked102 (List.rel_append checked108 (List.rel_append checked114 (List.rel_append checked120 (List.rel_append checked126 (List.rel_append checked132 (List.rel_append checked138 (List.rel_append checked144 (checked150)))))))))))))))))))))))))
#print axioms source_rows_checked
end Jacobson.Certificate.Stationarity.IntegerWitness

import Mathlib.Data.List.Forall2
import Jacobson.UniversalVarianceIntegerAllowance.Rows000
import Jacobson.UniversalVarianceIntegerAllowance.Rows006
import Jacobson.UniversalVarianceIntegerAllowance.Rows012
import Jacobson.UniversalVarianceIntegerAllowance.Rows018
import Jacobson.UniversalVarianceIntegerAllowance.Rows024
import Jacobson.UniversalVarianceIntegerAllowance.Rows030
import Jacobson.UniversalVarianceIntegerAllowance.Rows036
import Jacobson.UniversalVarianceIntegerAllowance.Rows042
import Jacobson.UniversalVarianceIntegerAllowance.Rows048
import Jacobson.UniversalVarianceIntegerAllowance.Rows054
import Jacobson.UniversalVarianceIntegerAllowance.Rows060
import Jacobson.UniversalVarianceIntegerAllowance.Rows066
import Jacobson.UniversalVarianceIntegerAllowance.Rows072
import Jacobson.UniversalVarianceIntegerAllowance.Rows078
import Jacobson.UniversalVarianceIntegerAllowance.Rows084
import Jacobson.UniversalVarianceIntegerAllowance.Rows090
import Jacobson.UniversalVarianceIntegerAllowance.Rows096
import Jacobson.UniversalVarianceIntegerAllowance.Rows102
import Jacobson.UniversalVarianceIntegerAllowance.Rows108
import Jacobson.UniversalVarianceIntegerAllowance.Rows114
import Jacobson.UniversalVarianceIntegerAllowance.Rows120
import Jacobson.UniversalVarianceIntegerAllowance.Rows126
import Jacobson.UniversalVarianceIntegerAllowance.Rows132
import Jacobson.UniversalVarianceIntegerAllowance.Rows138
import Jacobson.UniversalVarianceIntegerAllowance.Rows144
import Jacobson.UniversalVarianceIntegerAllowance.Rows150
namespace Jacobson.Certificate.UniversalVariance.IntegerWitness
open Orbits
set_option maxRecDepth 32768
set_option maxHeartbeats 0
noncomputable def records : List RawHost := records000 ++ records006 ++ records012 ++ records018 ++ records024 ++ records030 ++ records036 ++ records042 ++ records048 ++ records054 ++ records060 ++ records066 ++ records072 ++ records078 ++ records084 ++ records090 ++ records096 ++ records102 ++ records108 ++ records114 ++ records120 ++ records126 ++ records132 ++ records138 ++ records144 ++ records150
theorem source_rows_checked : List.Forall₂ (fun x y =>
    RootRowTolerance.rowCheck denominator objectiveScale budget x y = true) original records := by
  change List.Forall₂ _ (source000 ++ source006 ++ source012 ++ source018 ++ source024 ++ source030 ++ source036 ++ source042 ++ source048 ++ source054 ++ source060 ++ source066 ++ source072 ++ source078 ++ source084 ++ source090 ++ source096 ++ source102 ++ source108 ++ source114 ++ source120 ++ source126 ++ source132 ++ source138 ++ source144 ++ source150) _
  exact List.rel_append checked000 (List.rel_append checked006 (List.rel_append checked012 (List.rel_append checked018 (List.rel_append checked024 (List.rel_append checked030 (List.rel_append checked036 (List.rel_append checked042 (List.rel_append checked048 (List.rel_append checked054 (List.rel_append checked060 (List.rel_append checked066 (List.rel_append checked072 (List.rel_append checked078 (List.rel_append checked084 (List.rel_append checked090 (List.rel_append checked096 (List.rel_append checked102 (List.rel_append checked108 (List.rel_append checked114 (List.rel_append checked120 (List.rel_append checked126 (List.rel_append checked132 (List.rel_append checked138 (List.rel_append checked144 (checked150)))))))))))))))))))))))))
#print axioms source_rows_checked
end Jacobson.Certificate.UniversalVariance.IntegerWitness

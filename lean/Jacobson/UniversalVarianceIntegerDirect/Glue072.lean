import Jacobson.UniversalVarianceIntegerDirect.Check072
import Jacobson.UniversalVarianceIntegerAllowance.Rows072
import Jacobson.UniversalVarianceIntegerDirect.Check078
import Jacobson.UniversalVarianceIntegerAllowance.Rows078
import Jacobson.UniversalVarianceIntegerDirect.Check084
import Jacobson.UniversalVarianceIntegerAllowance.Rows084
import Jacobson.UniversalVarianceIntegerDirect.Check090
import Jacobson.UniversalVarianceIntegerAllowance.Rows090
import Jacobson.UniversalVarianceIntegerDirect.Check096
import Jacobson.UniversalVarianceIntegerAllowance.Rows096
import Jacobson.UniversalVarianceIntegerDirect.Check102
import Jacobson.UniversalVarianceIntegerAllowance.Rows102

namespace Jacobson.Certificate.UniversalVariance.IntegerDirect
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open IntegerCosets Local
theorem glueRows072 : IntegerWitness.records072.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 26850 (rawHostPolynomial IntegerWitness.row072)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 13010 (rawHostPolynomial IntegerWitness.row073)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 21106 (rawHostPolynomial IntegerWitness.row074)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 21045 (rawHostPolynomial IntegerWitness.row075)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 12857 (rawHostPolynomial IntegerWitness.row076)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 28711 (rawHostPolynomial IntegerWitness.row077)) && true)))))) = true
  have ok072 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 26850
      (rawHostPolynomial IntegerWitness.row072) = true := checked072
  have ok073 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 13010
      (rawHostPolynomial IntegerWitness.row073) = true := checked073
  have ok074 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 21106
      (rawHostPolynomial IntegerWitness.row074) = true := checked074
  have ok075 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 21045
      (rawHostPolynomial IntegerWitness.row075) = true := checked075
  have ok076 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 12857
      (rawHostPolynomial IntegerWitness.row076) = true := checked076
  have ok077 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 28711
      (rawHostPolynomial IntegerWitness.row077) = true := checked077
  simp only [ok072,ok073,ok074,ok075,ok076,ok077,Bool.true_and]
open IntegerCosets Local
theorem glueRows078 : IntegerWitness.records078.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 2919 (rawHostPolynomial IntegerWitness.row078)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 5805 (rawHostPolynomial IntegerWitness.row079)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 639 (rawHostPolynomial IntegerWitness.row080)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 8815 (rawHostPolynomial IntegerWitness.row081)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 3811 (rawHostPolynomial IntegerWitness.row082)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 5097 (rawHostPolynomial IntegerWitness.row083)) && true)))))) = true
  have ok078 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 2919
      (rawHostPolynomial IntegerWitness.row078) = true := checked078
  have ok079 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 5805
      (rawHostPolynomial IntegerWitness.row079) = true := checked079
  have ok080 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 639
      (rawHostPolynomial IntegerWitness.row080) = true := checked080
  have ok081 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 8815
      (rawHostPolynomial IntegerWitness.row081) = true := checked081
  have ok082 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 3811
      (rawHostPolynomial IntegerWitness.row082) = true := checked082
  have ok083 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 5097
      (rawHostPolynomial IntegerWitness.row083) = true := checked083
  simp only [ok078,ok079,ok080,ok081,ok082,ok083,Bool.true_and]
open IntegerCosets Local
theorem glueRows084 : IntegerWitness.records084.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 21225 (rawHostPolynomial IntegerWitness.row084)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 2923 (rawHostPolynomial IntegerWitness.row085)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4857 (rawHostPolynomial IntegerWitness.row086)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 2895 (rawHostPolynomial IntegerWitness.row087)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 31394 (rawHostPolynomial IntegerWitness.row088)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 17015 (rawHostPolynomial IntegerWitness.row089)) && true)))))) = true
  have ok084 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 21225
      (rawHostPolynomial IntegerWitness.row084) = true := checked084
  have ok085 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 2923
      (rawHostPolynomial IntegerWitness.row085) = true := checked085
  have ok086 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4857
      (rawHostPolynomial IntegerWitness.row086) = true := checked086
  have ok087 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 2895
      (rawHostPolynomial IntegerWitness.row087) = true := checked087
  have ok088 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 31394
      (rawHostPolynomial IntegerWitness.row088) = true := checked088
  have ok089 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 17015
      (rawHostPolynomial IntegerWitness.row089) = true := checked089
  simp only [ok084,ok085,ok086,ok087,ok088,ok089,Bool.true_and]
open IntegerCosets Local
theorem glueRows090 : IntegerWitness.records090.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 11083 (rawHostPolynomial IntegerWitness.row090)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22232 (rawHostPolynomial IntegerWitness.row091)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 6715 (rawHostPolynomial IntegerWitness.row092)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 15768 (rawHostPolynomial IntegerWitness.row093)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 24113 (rawHostPolynomial IntegerWitness.row094)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 20723 (rawHostPolynomial IntegerWitness.row095)) && true)))))) = true
  have ok090 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 11083
      (rawHostPolynomial IntegerWitness.row090) = true := checked090
  have ok091 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22232
      (rawHostPolynomial IntegerWitness.row091) = true := checked091
  have ok092 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 6715
      (rawHostPolynomial IntegerWitness.row092) = true := checked092
  have ok093 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 15768
      (rawHostPolynomial IntegerWitness.row093) = true := checked093
  have ok094 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 24113
      (rawHostPolynomial IntegerWitness.row094) = true := checked094
  have ok095 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 20723
      (rawHostPolynomial IntegerWitness.row095) = true := checked095
  simp only [ok090,ok091,ok092,ok093,ok094,ok095,Bool.true_and]
open IntegerCosets Local
theorem glueRows096 : IntegerWitness.records096.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 6717 (rawHostPolynomial IntegerWitness.row096)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 18168 (rawHostPolynomial IntegerWitness.row097)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 29481 (rawHostPolynomial IntegerWitness.row098)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22321 (rawHostPolynomial IntegerWitness.row099)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 6969 (rawHostPolynomial IntegerWitness.row100)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 23217 (rawHostPolynomial IntegerWitness.row101)) && true)))))) = true
  have ok096 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 6717
      (rawHostPolynomial IntegerWitness.row096) = true := checked096
  have ok097 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 18168
      (rawHostPolynomial IntegerWitness.row097) = true := checked097
  have ok098 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 29481
      (rawHostPolynomial IntegerWitness.row098) = true := checked098
  have ok099 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22321
      (rawHostPolynomial IntegerWitness.row099) = true := checked099
  have ok100 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 6969
      (rawHostPolynomial IntegerWitness.row100) = true := checked100
  have ok101 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 23217
      (rawHostPolynomial IntegerWitness.row101) = true := checked101
  simp only [ok096,ok097,ok098,ok099,ok100,ok101,Bool.true_and]
open IntegerCosets Local
theorem glueRows102 : IntegerWitness.records102.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 5869 (rawHostPolynomial IntegerWitness.row102)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 3943 (rawHostPolynomial IntegerWitness.row103)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 2927 (rawHostPolynomial IntegerWitness.row104)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22189 (rawHostPolynomial IntegerWitness.row105)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 31458 (rawHostPolynomial IntegerWitness.row106)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 19303 (rawHostPolynomial IntegerWitness.row107)) && true)))))) = true
  have ok102 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 5869
      (rawHostPolynomial IntegerWitness.row102) = true := checked102
  have ok103 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 3943
      (rawHostPolynomial IntegerWitness.row103) = true := checked103
  have ok104 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 2927
      (rawHostPolynomial IntegerWitness.row104) = true := checked104
  have ok105 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22189
      (rawHostPolynomial IntegerWitness.row105) = true := checked105
  have ok106 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 31458
      (rawHostPolynomial IntegerWitness.row106) = true := checked106
  have ok107 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 19303
      (rawHostPolynomial IntegerWitness.row107) = true := checked107
  simp only [ok102,ok103,ok104,ok105,ok106,ok107,Bool.true_and]

end Jacobson.Certificate.UniversalVariance.IntegerDirect

import Jacobson.UniversalVarianceIntegerDirect.Check108
import Jacobson.UniversalVarianceIntegerAllowance.Rows108
import Jacobson.UniversalVarianceIntegerDirect.Check114
import Jacobson.UniversalVarianceIntegerAllowance.Rows114
import Jacobson.UniversalVarianceIntegerDirect.Check120
import Jacobson.UniversalVarianceIntegerAllowance.Rows120
import Jacobson.UniversalVarianceIntegerDirect.Check126
import Jacobson.UniversalVarianceIntegerAllowance.Rows126
import Jacobson.UniversalVarianceIntegerDirect.Check132
import Jacobson.UniversalVarianceIntegerAllowance.Rows132
import Jacobson.UniversalVarianceIntegerDirect.Check138
import Jacobson.UniversalVarianceIntegerAllowance.Rows138

namespace Jacobson.Certificate.UniversalVariance.IntegerDirect
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open IntegerCosets Local
theorem glueRows108 : IntegerWitness.records108.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 32152 (rawHostPolynomial IntegerWitness.row108)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 6719 (rawHostPolynomial IntegerWitness.row109)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 20731 (rawHostPolynomial IntegerWitness.row110)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 20979 (rawHostPolynomial IntegerWitness.row111)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 17023 (rawHostPolynomial IntegerWitness.row112)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 13117 (rawHostPolynomial IntegerWitness.row113)) && true)))))) = true
  have ok108 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 32152
      (rawHostPolynomial IntegerWitness.row108) = true := checked108
  have ok109 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 6719
      (rawHostPolynomial IntegerWitness.row109) = true := checked109
  have ok110 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 20731
      (rawHostPolynomial IntegerWitness.row110) = true := checked110
  have ok111 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 20979
      (rawHostPolynomial IntegerWitness.row111) = true := checked111
  have ok112 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 17023
      (rawHostPolynomial IntegerWitness.row112) = true := checked112
  have ok113 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 13117
      (rawHostPolynomial IntegerWitness.row113) = true := checked113
  simp only [ok108,ok109,ok110,ok111,ok112,ok113,Bool.true_and]
open IntegerCosets Local
theorem glueRows114 : IntegerWitness.records114.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 21118 (rawHostPolynomial IntegerWitness.row114)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22134 (rawHostPolynomial IntegerWitness.row115)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 6971 (rawHostPolynomial IntegerWitness.row116)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 15770 (rawHostPolynomial IntegerWitness.row117)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 31289 (rawHostPolynomial IntegerWitness.row118)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 6973 (rawHostPolynomial IntegerWitness.row119)) && true)))))) = true
  have ok114 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 21118
      (rawHostPolynomial IntegerWitness.row114) = true := checked114
  have ok115 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22134
      (rawHostPolynomial IntegerWitness.row115) = true := checked115
  have ok116 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 6971
      (rawHostPolynomial IntegerWitness.row116) = true := checked116
  have ok117 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 15770
      (rawHostPolynomial IntegerWitness.row117) = true := checked117
  have ok118 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 31289
      (rawHostPolynomial IntegerWitness.row118) = true := checked118
  have ok119 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 6973
      (rawHostPolynomial IntegerWitness.row119) = true := checked119
  simp only [ok114,ok115,ok116,ok117,ok118,ok119,Bool.true_and]
open IntegerCosets Local
theorem glueRows120 : IntegerWitness.records120.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 24117 (rawHostPolynomial IntegerWitness.row120)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 23431 (rawHostPolynomial IntegerWitness.row121)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 23221 (rawHostPolynomial IntegerWitness.row122)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 5871 (rawHostPolynomial IntegerWitness.row123)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22253 (rawHostPolynomial IntegerWitness.row124)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 5885 (rawHostPolynomial IntegerWitness.row125)) && true)))))) = true
  have ok120 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 24117
      (rawHostPolynomial IntegerWitness.row120) = true := checked120
  have ok121 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 23431
      (rawHostPolynomial IntegerWitness.row121) = true := checked121
  have ok122 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 23221
      (rawHostPolynomial IntegerWitness.row122) = true := checked122
  have ok123 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 5871
      (rawHostPolynomial IntegerWitness.row123) = true := checked123
  have ok124 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22253
      (rawHostPolynomial IntegerWitness.row124) = true := checked124
  have ok125 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 5885
      (rawHostPolynomial IntegerWitness.row125) = true := checked125
  simp only [ok120,ok121,ok122,ok123,ok124,ok125,Bool.true_and]
open IntegerCosets Local
theorem glueRows126 : IntegerWitness.records126.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 32153 (rawHostPolynomial IntegerWitness.row126)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 29673 (rawHostPolynomial IntegerWitness.row127)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22142 (rawHostPolynomial IntegerWitness.row128)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 24182 (rawHostPolynomial IntegerWitness.row129)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 21497 (rawHostPolynomial IntegerWitness.row130)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 15165 (rawHostPolynomial IntegerWitness.row131)) && true)))))) = true
  have ok126 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 32153
      (rawHostPolynomial IntegerWitness.row126) = true := checked126
  have ok127 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 29673
      (rawHostPolynomial IntegerWitness.row127) = true := checked127
  have ok128 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22142
      (rawHostPolynomial IntegerWitness.row128) = true := checked128
  have ok129 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 24182
      (rawHostPolynomial IntegerWitness.row129) = true := checked129
  have ok130 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 21497
      (rawHostPolynomial IntegerWitness.row130) = true := checked130
  have ok131 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 15165
      (rawHostPolynomial IntegerWitness.row131) = true := checked131
  simp only [ok126,ok127,ok128,ok129,ok130,ok131,Bool.true_and]
open IntegerCosets Local
theorem glueRows132 : IntegerWitness.records132.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 7099 (rawHostPolynomial IntegerWitness.row132)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 28611 (rawHostPolynomial IntegerWitness.row133)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 31545 (rawHostPolynomial IntegerWitness.row134)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22387 (rawHostPolynomial IntegerWitness.row135)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22390 (rawHostPolynomial IntegerWitness.row136)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 30963 (rawHostPolynomial IntegerWitness.row137)) && true)))))) = true
  have ok132 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 7099
      (rawHostPolynomial IntegerWitness.row132) = true := checked132
  have ok133 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 28611
      (rawHostPolynomial IntegerWitness.row133) = true := checked133
  have ok134 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 31545
      (rawHostPolynomial IntegerWitness.row134) = true := checked134
  have ok135 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22387
      (rawHostPolynomial IntegerWitness.row135) = true := checked135
  have ok136 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22390
      (rawHostPolynomial IntegerWitness.row136) = true := checked136
  have ok137 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 30963
      (rawHostPolynomial IntegerWitness.row137) = true := checked137
  simp only [ok132,ok133,ok134,ok135,ok136,ok137,Bool.true_and]
open IntegerCosets Local
theorem glueRows138 : IntegerWitness.records138.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 6127 (rawHostPolynomial IntegerWitness.row138)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 12263 (rawHostPolynomial IntegerWitness.row139)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22269 (rawHostPolynomial IntegerWitness.row140)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 26351 (rawHostPolynomial IntegerWitness.row141)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 31219 (rawHostPolynomial IntegerWitness.row142)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 24538 (rawHostPolynomial IntegerWitness.row143)) && true)))))) = true
  have ok138 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 6127
      (rawHostPolynomial IntegerWitness.row138) = true := checked138
  have ok139 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 12263
      (rawHostPolynomial IntegerWitness.row139) = true := checked139
  have ok140 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22269
      (rawHostPolynomial IntegerWitness.row140) = true := checked140
  have ok141 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 26351
      (rawHostPolynomial IntegerWitness.row141) = true := checked141
  have ok142 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 31219
      (rawHostPolynomial IntegerWitness.row142) = true := checked142
  have ok143 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 24538
      (rawHostPolynomial IntegerWitness.row143) = true := checked143
  simp only [ok138,ok139,ok140,ok141,ok142,ok143,Bool.true_and]

end Jacobson.Certificate.UniversalVariance.IntegerDirect

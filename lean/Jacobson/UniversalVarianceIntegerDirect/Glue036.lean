import Jacobson.UniversalVarianceIntegerDirect.Check036
import Jacobson.UniversalVarianceIntegerAllowance.Rows036
import Jacobson.UniversalVarianceIntegerDirect.Check042
import Jacobson.UniversalVarianceIntegerAllowance.Rows042
import Jacobson.UniversalVarianceIntegerDirect.Check048
import Jacobson.UniversalVarianceIntegerAllowance.Rows048
import Jacobson.UniversalVarianceIntegerDirect.Check054
import Jacobson.UniversalVarianceIntegerAllowance.Rows054
import Jacobson.UniversalVarianceIntegerDirect.Check060
import Jacobson.UniversalVarianceIntegerAllowance.Rows060
import Jacobson.UniversalVarianceIntegerDirect.Check066
import Jacobson.UniversalVarianceIntegerAllowance.Rows066

namespace Jacobson.Certificate.UniversalVariance.IntegerDirect
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open IntegerCosets Local
theorem glueRows036 : IntegerWitness.records036.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 29706 (rawHostPolynomial IntegerWitness.row036)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4653 (rawHostPolynomial IntegerWitness.row037)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 1731 (rawHostPolynomial IntegerWitness.row038)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 30992 (rawHostPolynomial IntegerWitness.row039)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 13452 (rawHostPolynomial IntegerWitness.row040)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 29448 (rawHostPolynomial IntegerWitness.row041)) && true)))))) = true
  have ok036 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 29706
      (rawHostPolynomial IntegerWitness.row036) = true := checked036
  have ok037 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4653
      (rawHostPolynomial IntegerWitness.row037) = true := checked037
  have ok038 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 1731
      (rawHostPolynomial IntegerWitness.row038) = true := checked038
  have ok039 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 30992
      (rawHostPolynomial IntegerWitness.row039) = true := checked039
  have ok040 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 13452
      (rawHostPolynomial IntegerWitness.row040) = true := checked040
  have ok041 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 29448
      (rawHostPolynomial IntegerWitness.row041) = true := checked041
  simp only [ok036,ok037,ok038,ok039,ok040,ok041,Bool.true_and]
open IntegerCosets Local
theorem glueRows042 : IntegerWitness.records042.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 5304 (rawHostPolynomial IntegerWitness.row042)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 126 (rawHostPolynomial IntegerWitness.row043)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 9442 (rawHostPolynomial IntegerWitness.row044)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 8302 (rawHostPolynomial IntegerWitness.row045)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 15426 (rawHostPolynomial IntegerWitness.row046)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 28679 (rawHostPolynomial IntegerWitness.row047)) && true)))))) = true
  have ok042 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 5304
      (rawHostPolynomial IntegerWitness.row042) = true := checked042
  have ok043 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 126
      (rawHostPolynomial IntegerWitness.row043) = true := checked043
  have ok044 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 9442
      (rawHostPolynomial IntegerWitness.row044) = true := checked044
  have ok045 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 8302
      (rawHostPolynomial IntegerWitness.row045) = true := checked045
  have ok046 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 15426
      (rawHostPolynomial IntegerWitness.row046) = true := checked046
  have ok047 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 28679
      (rawHostPolynomial IntegerWitness.row047) = true := checked047
  simp only [ok042,ok043,ok044,ok045,ok046,ok047,Bool.true_and]
open IntegerCosets Local
theorem glueRows048 : IntegerWitness.records048.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 24636 (rawHostPolynomial IntegerWitness.row048)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4728 (rawHostPolynomial IntegerWitness.row049)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 1752 (rawHostPolynomial IntegerWitness.row050)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4905 (rawHostPolynomial IntegerWitness.row051)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 21041 (rawHostPolynomial IntegerWitness.row052)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 17016 (rawHostPolynomial IntegerWitness.row053)) && true)))))) = true
  have ok048 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 24636
      (rawHostPolynomial IntegerWitness.row048) = true := checked048
  have ok049 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4728
      (rawHostPolynomial IntegerWitness.row049) = true := checked049
  have ok050 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 1752
      (rawHostPolynomial IntegerWitness.row050) = true := checked050
  have ok051 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4905
      (rawHostPolynomial IntegerWitness.row051) = true := checked051
  have ok052 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 21041
      (rawHostPolynomial IntegerWitness.row052) = true := checked052
  have ok053 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 17016
      (rawHostPolynomial IntegerWitness.row053) = true := checked053
  simp only [ok048,ok049,ok050,ok051,ok052,ok053,Bool.true_and]
open IntegerCosets Local
theorem glueRows054 : IntegerWitness.records054.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 631 (rawHostPolynomial IntegerWitness.row054)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 1763 (rawHostPolynomial IntegerWitness.row055)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4841 (rawHostPolynomial IntegerWitness.row056)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 2887 (rawHostPolynomial IntegerWitness.row057)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22216 (rawHostPolynomial IntegerWitness.row058)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4001 (rawHostPolynomial IntegerWitness.row059)) && true)))))) = true
  have ok054 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 631
      (rawHostPolynomial IntegerWitness.row054) = true := checked054
  have ok055 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 1763
      (rawHostPolynomial IntegerWitness.row055) = true := checked055
  have ok056 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4841
      (rawHostPolynomial IntegerWitness.row056) = true := checked056
  have ok057 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 2887
      (rawHostPolynomial IntegerWitness.row057) = true := checked057
  have ok058 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22216
      (rawHostPolynomial IntegerWitness.row058) = true := checked058
  have ok059 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4001
      (rawHostPolynomial IntegerWitness.row059) = true := checked059
  simp only [ok054,ok055,ok056,ok057,ok058,ok059,Bool.true_and]
open IntegerCosets Local
theorem glueRows060 : IntegerWitness.records060.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 8814 (rawHostPolynomial IntegerWitness.row060)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 18152 (rawHostPolynomial IntegerWitness.row061)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 20353 (rawHostPolynomial IntegerWitness.row062)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 16999 (rawHostPolynomial IntegerWitness.row063)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 16927 (rawHostPolynomial IntegerWitness.row064)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 5033 (rawHostPolynomial IntegerWitness.row065)) && true)))))) = true
  have ok060 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 8814
      (rawHostPolynomial IntegerWitness.row060) = true := checked060
  have ok061 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 18152
      (rawHostPolynomial IntegerWitness.row061) = true := checked061
  have ok062 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 20353
      (rawHostPolynomial IntegerWitness.row062) = true := checked062
  have ok063 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 16999
      (rawHostPolynomial IntegerWitness.row063) = true := checked063
  have ok064 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 16927
      (rawHostPolynomial IntegerWitness.row064) = true := checked064
  have ok065 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 5033
      (rawHostPolynomial IntegerWitness.row065) = true := checked065
  simp only [ok060,ok061,ok062,ok063,ok064,ok065,Bool.true_and]
open IntegerCosets Local
theorem glueRows066 : IntegerWitness.records066.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 8847 (rawHostPolynomial IntegerWitness.row066)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 5848 (rawHostPolynomial IntegerWitness.row067)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 23202 (rawHostPolynomial IntegerWitness.row068)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4909 (rawHostPolynomial IntegerWitness.row069)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 1784 (rawHostPolynomial IntegerWitness.row070)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4907 (rawHostPolynomial IntegerWitness.row071)) && true)))))) = true
  have ok066 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 8847
      (rawHostPolynomial IntegerWitness.row066) = true := checked066
  have ok067 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 5848
      (rawHostPolynomial IntegerWitness.row067) = true := checked067
  have ok068 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 23202
      (rawHostPolynomial IntegerWitness.row068) = true := checked068
  have ok069 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4909
      (rawHostPolynomial IntegerWitness.row069) = true := checked069
  have ok070 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 1784
      (rawHostPolynomial IntegerWitness.row070) = true := checked070
  have ok071 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4907
      (rawHostPolynomial IntegerWitness.row071) = true := checked071
  simp only [ok066,ok067,ok068,ok069,ok070,ok071,Bool.true_and]

end Jacobson.Certificate.UniversalVariance.IntegerDirect

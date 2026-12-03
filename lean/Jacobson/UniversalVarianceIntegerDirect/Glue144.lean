import Jacobson.UniversalVarianceIntegerDirect.Check144
import Jacobson.UniversalVarianceIntegerAllowance.Rows144
import Jacobson.UniversalVarianceIntegerDirect.Check150
import Jacobson.UniversalVarianceIntegerAllowance.Rows150

namespace Jacobson.Certificate.UniversalVariance.IntegerDirect
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open IntegerCosets Local
theorem glueRows144 : IntegerWitness.records144.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22007 (rawHostPolynomial IntegerWitness.row144)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 16283 (rawHostPolynomial IntegerWitness.row145)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 24501 (rawHostPolynomial IntegerWitness.row146)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 30447 (rawHostPolynomial IntegerWitness.row147)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4095 (rawHostPolynomial IntegerWitness.row148)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 32667 (rawHostPolynomial IntegerWitness.row149)) && true)))))) = true
  have ok144 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22007
      (rawHostPolynomial IntegerWitness.row144) = true := checked144
  have ok145 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 16283
      (rawHostPolynomial IntegerWitness.row145) = true := checked145
  have ok146 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 24501
      (rawHostPolynomial IntegerWitness.row146) = true := checked146
  have ok147 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 30447
      (rawHostPolynomial IntegerWitness.row147) = true := checked147
  have ok148 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4095
      (rawHostPolynomial IntegerWitness.row148) = true := checked148
  have ok149 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 32667
      (rawHostPolynomial IntegerWitness.row149) = true := checked149
  simp only [ok144,ok145,ok146,ok147,ok148,ok149,Bool.true_and]
open IntegerCosets Local
theorem glueRows150 : IntegerWitness.records150.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22519 (rawHostPolynomial IntegerWitness.row150)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 30587 (rawHostPolynomial IntegerWitness.row151)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22527 (rawHostPolynomial IntegerWitness.row152)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 30591 (rawHostPolynomial IntegerWitness.row153)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 32763 (rawHostPolynomial IntegerWitness.row154)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 32767 (rawHostPolynomial IntegerWitness.row155)) && true)))))) = true
  have ok150 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22519
      (rawHostPolynomial IntegerWitness.row150) = true := checked150
  have ok151 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 30587
      (rawHostPolynomial IntegerWitness.row151) = true := checked151
  have ok152 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 22527
      (rawHostPolynomial IntegerWitness.row152) = true := checked152
  have ok153 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 30591
      (rawHostPolynomial IntegerWitness.row153) = true := checked153
  have ok154 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 32763
      (rawHostPolynomial IntegerWitness.row154) = true := checked154
  have ok155 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 32767
      (rawHostPolynomial IntegerWitness.row155) = true := checked155
  simp only [ok150,ok151,ok152,ok153,ok154,ok155,Bool.true_and]

end Jacobson.Certificate.UniversalVariance.IntegerDirect

import Jacobson.UniversalVarianceIntegerDirect.Check000
import Jacobson.UniversalVarianceIntegerAllowance.Rows000
import Jacobson.UniversalVarianceIntegerDirect.Check006
import Jacobson.UniversalVarianceIntegerAllowance.Rows006
import Jacobson.UniversalVarianceIntegerDirect.Check012
import Jacobson.UniversalVarianceIntegerAllowance.Rows012
import Jacobson.UniversalVarianceIntegerDirect.Check018
import Jacobson.UniversalVarianceIntegerAllowance.Rows018
import Jacobson.UniversalVarianceIntegerDirect.Check024
import Jacobson.UniversalVarianceIntegerAllowance.Rows024
import Jacobson.UniversalVarianceIntegerDirect.Check030
import Jacobson.UniversalVarianceIntegerAllowance.Rows030

namespace Jacobson.Certificate.UniversalVariance.IntegerDirect
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open IntegerCosets Local
theorem glueRows000 : IntegerWitness.records000.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 0 (rawHostPolynomial IntegerWitness.row000)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 16384 (rawHostPolynomial IntegerWitness.row001)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 16388 (rawHostPolynomial IntegerWitness.row002)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 96 (rawHostPolynomial IntegerWitness.row003)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 608 (rawHostPolynomial IntegerWitness.row004)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 28 (rawHostPolynomial IntegerWitness.row005)) && true)))))) = true
  have ok000 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 0
      (rawHostPolynomial IntegerWitness.row000) = true := checked000
  have ok001 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 16384
      (rawHostPolynomial IntegerWitness.row001) = true := checked001
  have ok002 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 16388
      (rawHostPolynomial IntegerWitness.row002) = true := checked002
  have ok003 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 96
      (rawHostPolynomial IntegerWitness.row003) = true := checked003
  have ok004 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 608
      (rawHostPolynomial IntegerWitness.row004) = true := checked004
  have ok005 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 28
      (rawHostPolynomial IntegerWitness.row005) = true := checked005
  simp only [ok000,ok001,ok002,ok003,ok004,ok005,Bool.true_and]
open IntegerCosets Local
theorem glueRows006 : IntegerWitness.records006.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 20496 (rawHostPolynomial IntegerWitness.row006)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 6400 (rawHostPolynomial IntegerWitness.row007)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 16420 (rawHostPolynomial IntegerWitness.row008)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 16412 (rawHostPolynomial IntegerWitness.row009)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 24588 (rawHostPolynomial IntegerWitness.row010)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 10512 (rawHostPolynomial IntegerWitness.row011)) && true)))))) = true
  have ok006 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 20496
      (rawHostPolynomial IntegerWitness.row006) = true := checked006
  have ok007 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 6400
      (rawHostPolynomial IntegerWitness.row007) = true := checked007
  have ok008 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 16420
      (rawHostPolynomial IntegerWitness.row008) = true := checked008
  have ok009 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 16412
      (rawHostPolynomial IntegerWitness.row009) = true := checked009
  have ok010 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 24588
      (rawHostPolynomial IntegerWitness.row010) = true := checked010
  have ok011 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 10512
      (rawHostPolynomial IntegerWitness.row011) = true := checked011
  simp only [ok006,ok007,ok008,ok009,ok010,ok011,Bool.true_and]
open IntegerCosets Local
theorem glueRows012 : IntegerWitness.records012.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4680 (rawHostPolynomial IntegerWitness.row012)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 8290 (rawHostPolynomial IntegerWitness.row013)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 624 (rawHostPolynomial IntegerWitness.row014)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 60 (rawHostPolynomial IntegerWitness.row015)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 20528 (rawHostPolynomial IntegerWitness.row016)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 8266 (rawHostPolynomial IntegerWitness.row017)) && true)))))) = true
  have ok012 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4680
      (rawHostPolynomial IntegerWitness.row012) = true := checked012
  have ok013 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 8290
      (rawHostPolynomial IntegerWitness.row013) = true := checked013
  have ok014 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 624
      (rawHostPolynomial IntegerWitness.row014) = true := checked014
  have ok015 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 60
      (rawHostPolynomial IntegerWitness.row015) = true := checked015
  have ok016 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 20528
      (rawHostPolynomial IntegerWitness.row016) = true := checked016
  have ok017 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 8266
      (rawHostPolynomial IntegerWitness.row017) = true := checked017
  simp only [ok012,ok013,ok014,ok015,ok016,ok017,Bool.true_and]
open IntegerCosets Local
theorem glueRows018 : IntegerWitness.records018.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 24604 (rawHostPolynomial IntegerWitness.row018)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 29248 (rawHostPolynomial IntegerWitness.row019)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 29192 (rawHostPolynomial IntegerWitness.row020)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4712 (rawHostPolynomial IntegerWitness.row021)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4776 (rawHostPolynomial IntegerWitness.row022)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4649 (rawHostPolynomial IntegerWitness.row023)) && true)))))) = true
  have ok018 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 24604
      (rawHostPolynomial IntegerWitness.row018) = true := checked018
  have ok019 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 29248
      (rawHostPolynomial IntegerWitness.row019) = true := checked019
  have ok020 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 29192
      (rawHostPolynomial IntegerWitness.row020) = true := checked020
  have ok021 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4712
      (rawHostPolynomial IntegerWitness.row021) = true := checked021
  have ok022 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4776
      (rawHostPolynomial IntegerWitness.row022) = true := checked022
  have ok023 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4649
      (rawHostPolynomial IntegerWitness.row023) = true := checked023
  simp only [ok018,ok019,ok020,ok021,ok022,ok023,Bool.true_and]
open IntegerCosets Local
theorem glueRows024 : IntegerWitness.records024.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 26896 (rawHostPolynomial IntegerWitness.row024)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 929 (rawHostPolynomial IntegerWitness.row025)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 12295 (rawHostPolynomial IntegerWitness.row026)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 9313 (rawHostPolynomial IntegerWitness.row027)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4696 (rawHostPolynomial IntegerWitness.row028)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 16993 (rawHostPolynomial IntegerWitness.row029)) && true)))))) = true
  have ok024 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 26896
      (rawHostPolynomial IntegerWitness.row024) = true := checked024
  have ok025 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 929
      (rawHostPolynomial IntegerWitness.row025) = true := checked025
  have ok026 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 12295
      (rawHostPolynomial IntegerWitness.row026) = true := checked026
  have ok027 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 9313
      (rawHostPolynomial IntegerWitness.row027) = true := checked027
  have ok028 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 4696
      (rawHostPolynomial IntegerWitness.row028) = true := checked028
  have ok029 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 16993
      (rawHostPolynomial IntegerWitness.row029) = true := checked029
  simp only [ok024,ok025,ok026,ok027,ok028,ok029,Bool.true_and]
open IntegerCosets Local
theorem glueRows030 : IntegerWitness.records030.all
    (fun r => DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) r.mask (rawHostPolynomial r)) = true := by
  change ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 21009 (rawHostPolynomial IntegerWitness.row030)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 6412 (rawHostPolynomial IntegerWitness.row031)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 24620 (rawHostPolynomial IntegerWitness.row032)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 28700 (rawHostPolynomial IntegerWitness.row033)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 5832 (rawHostPolynomial IntegerWitness.row034)) && ((DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 1768 (rawHostPolynomial IntegerWitness.row035)) && true)))))) = true
  have ok030 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 21009
      (rawHostPolynomial IntegerWitness.row030) = true := checked030
  have ok031 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 6412
      (rawHostPolynomial IntegerWitness.row031) = true := checked031
  have ok032 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 24620
      (rawHostPolynomial IntegerWitness.row032) = true := checked032
  have ok033 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 28700
      (rawHostPolynomial IntegerWitness.row033) = true := checked033
  have ok034 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 5832
      (rawHostPolynomial IntegerWitness.row034) = true := checked034
  have ok035 : DirectCoset.check 100 tables0 tables2 tables4 ((2:Int)^72) 1768
      (rawHostPolynomial IntegerWitness.row035) = true := checked035
  simp only [ok030,ok031,ok032,ok033,ok034,ok035,Bool.true_and]

end Jacobson.Certificate.UniversalVariance.IntegerDirect

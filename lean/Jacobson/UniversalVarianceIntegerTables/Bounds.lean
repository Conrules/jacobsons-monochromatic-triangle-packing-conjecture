import Jacobson.UniversalVarianceIntegerTables.Tables
import Jacobson.CertificateRootedBounds
import Jacobson.UniversalVarianceIntegerTables.DataCaps00
import Jacobson.UniversalVarianceIntegerTables.DataCaps01
import Jacobson.UniversalVarianceIntegerTables.DataCaps02
import Jacobson.UniversalVarianceIntegerTables.DataCaps03
import Jacobson.UniversalVarianceIntegerTables.DataCaps04

namespace Jacobson.Certificate.UniversalVariance.IntegerTables
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private theorem dataBound00 : table00.allBounded ((2:Int)^72) = true := by
  change [window00_00,window00_04].all (fun w => windowNormOK w ((2:Int)^72)) = true
  simp only [List.all_cons, List.all_nil, Bool.true_and, window00_00_data_cap,window00_04_data_cap]
private theorem dataBound01 : table01.allBounded ((2:Int)^72) = true := by
  change [window01_00,window01_01,window01_02,window01_03,window01_04,window01_05,window01_06,window01_07,window01_08,window01_09,window01_10,window01_11,window01_12,window01_13,window01_14,window01_15,window01_16,window01_17,window01_18,window01_19,window01_20,window01_21,window01_22,window01_23,window01_24,window01_25,window01_26,window01_27,window01_28,window01_29,window01_30,window01_31].all (fun w => windowNormOK w ((2:Int)^72)) = true
  simp only [List.all_cons, List.all_nil, Bool.true_and, window01_00_data_cap,window01_01_data_cap,window01_02_data_cap,window01_03_data_cap,window01_04_data_cap,window01_05_data_cap,window01_06_data_cap,window01_07_data_cap,window01_08_data_cap,window01_09_data_cap,window01_10_data_cap,window01_11_data_cap,window01_12_data_cap,window01_13_data_cap,window01_14_data_cap,window01_15_data_cap,window01_16_data_cap,window01_17_data_cap,window01_18_data_cap,window01_19_data_cap,window01_20_data_cap,window01_21_data_cap,window01_22_data_cap,window01_23_data_cap,window01_24_data_cap,window01_25_data_cap,window01_26_data_cap,window01_27_data_cap,window01_28_data_cap,window01_29_data_cap,window01_30_data_cap,window01_31_data_cap]
private theorem dataBound02 : table02.allBounded ((2:Int)^72) = true := by
  change [window02_00,window02_01,window02_02,window02_03,window02_04,window02_05,window02_06,window02_07,window02_08,window02_09,window02_10,window02_11,window02_12,window02_13,window02_14,window02_15,window02_16,window02_17,window02_18,window02_19,window02_20,window02_21,window02_22,window02_23,window02_24,window02_25,window02_26,window02_27,window02_28,window02_29,window02_30,window02_31].all (fun w => windowNormOK w ((2:Int)^72)) = true
  simp only [List.all_cons, List.all_nil, Bool.true_and, window02_00_data_cap,window02_01_data_cap,window02_02_data_cap,window02_03_data_cap,window02_04_data_cap,window02_05_data_cap,window02_06_data_cap,window02_07_data_cap,window02_08_data_cap,window02_09_data_cap,window02_10_data_cap,window02_11_data_cap,window02_12_data_cap,window02_13_data_cap,window02_14_data_cap,window02_15_data_cap,window02_16_data_cap,window02_17_data_cap,window02_18_data_cap,window02_19_data_cap,window02_20_data_cap,window02_21_data_cap,window02_22_data_cap,window02_23_data_cap,window02_24_data_cap,window02_25_data_cap,window02_26_data_cap,window02_27_data_cap,window02_28_data_cap,window02_29_data_cap,window02_30_data_cap,window02_31_data_cap]
private theorem dataBound03 : table03.allBounded ((2:Int)^72) = true := by
  change [window03_00,window03_02,window03_04,window03_06,window03_08,window03_10,window03_12,window03_14].all (fun w => windowNormOK w ((2:Int)^72)) = true
  simp only [List.all_cons, List.all_nil, Bool.true_and, window03_00_data_cap,window03_02_data_cap,window03_04_data_cap,window03_06_data_cap,window03_08_data_cap,window03_10_data_cap,window03_12_data_cap,window03_14_data_cap]
private theorem dataBound04 : table04.allBounded ((2:Int)^72) = true := by
  change [window04_00,window04_02,window04_04,window04_06,window04_08,window04_10,window04_12,window04_14].all (fun w => windowNormOK w ((2:Int)^72)) = true
  simp only [List.all_cons, List.all_nil, Bool.true_and, window04_00_data_cap,window04_02_data_cap,window04_04_data_cap,window04_06_data_cap,window04_08_data_cap,window04_10_data_cap,window04_12_data_cap,window04_14_data_cap]
private theorem dataBound05 : table05.allBounded ((2:Int)^72) = true := by
  change [window05_00,window05_02,window05_04,window05_06,window05_08,window05_10,window05_12,window05_14].all (fun w => windowNormOK w ((2:Int)^72)) = true
  simp only [List.all_cons, List.all_nil, Bool.true_and, window05_00_data_cap,window05_02_data_cap,window05_04_data_cap,window05_06_data_cap,window05_08_data_cap,window05_10_data_cap,window05_12_data_cap,window05_14_data_cap]
private theorem dataBound06 : table06.allBounded ((2:Int)^72) = true := by
  change [window06_00,window06_02,window06_04,window06_06,window06_08,window06_10,window06_12,window06_14].all (fun w => windowNormOK w ((2:Int)^72)) = true
  simp only [List.all_cons, List.all_nil, Bool.true_and, window06_00_data_cap,window06_02_data_cap,window06_04_data_cap,window06_06_data_cap,window06_08_data_cap,window06_10_data_cap,window06_12_data_cap,window06_14_data_cap]
private theorem dataBound07 : table07.allBounded ((2:Int)^72) = true := by
  change [window07_00,window07_02,window07_04,window07_06,window07_08,window07_10,window07_12,window07_14].all (fun w => windowNormOK w ((2:Int)^72)) = true
  simp only [List.all_cons, List.all_nil, Bool.true_and, window07_00_data_cap,window07_02_data_cap,window07_04_data_cap,window07_06_data_cap,window07_08_data_cap,window07_10_data_cap,window07_12_data_cap,window07_14_data_cap]
private theorem dataBound08 : table08.allBounded ((2:Int)^72) = true := by
  change [window08_00,window08_02,window08_04,window08_06,window08_08,window08_10,window08_12,window08_14].all (fun w => windowNormOK w ((2:Int)^72)) = true
  simp only [List.all_cons, List.all_nil, Bool.true_and, window08_00_data_cap,window08_02_data_cap,window08_04_data_cap,window08_06_data_cap,window08_08_data_cap,window08_10_data_cap,window08_12_data_cap,window08_14_data_cap]
private theorem dataBound09 : table09.allBounded ((2:Int)^72) = true := by
  change [window09_00,window09_02,window09_04,window09_06,window09_08,window09_10,window09_12,window09_14].all (fun w => windowNormOK w ((2:Int)^72)) = true
  simp only [List.all_cons, List.all_nil, Bool.true_and, window09_00_data_cap,window09_02_data_cap,window09_04_data_cap,window09_06_data_cap,window09_08_data_cap,window09_10_data_cap,window09_12_data_cap,window09_14_data_cap]
private theorem dataBound10 : table10.allBounded ((2:Int)^72) = true := by
  change [window10_00,window10_02,window10_04,window10_06,window10_08,window10_10,window10_12,window10_14].all (fun w => windowNormOK w ((2:Int)^72)) = true
  simp only [List.all_cons, List.all_nil, Bool.true_and, window10_00_data_cap,window10_02_data_cap,window10_04_data_cap,window10_06_data_cap,window10_08_data_cap,window10_10_data_cap,window10_12_data_cap,window10_14_data_cap]
private theorem dataBound11 : table11.allBounded ((2:Int)^72) = true := by
  change [window11_00,window11_02,window11_04,window11_06,window11_08,window11_10,window11_12,window11_14].all (fun w => windowNormOK w ((2:Int)^72)) = true
  simp only [List.all_cons, List.all_nil, Bool.true_and, window11_00_data_cap,window11_02_data_cap,window11_04_data_cap,window11_06_data_cap,window11_08_data_cap,window11_10_data_cap,window11_12_data_cap,window11_14_data_cap]
private theorem dataBound12 : table12.allBounded ((2:Int)^72) = true := by
  change [window12_00,window12_02,window12_04,window12_06,window12_08,window12_10,window12_12,window12_14].all (fun w => windowNormOK w ((2:Int)^72)) = true
  simp only [List.all_cons, List.all_nil, Bool.true_and, window12_00_data_cap,window12_02_data_cap,window12_04_data_cap,window12_06_data_cap,window12_08_data_cap,window12_10_data_cap,window12_12_data_cap,window12_14_data_cap]
private theorem dataBound13 : table13.allBounded ((2:Int)^72) = true := by
  change [window13_00,window13_02,window13_04,window13_06,window13_08,window13_10,window13_12,window13_14].all (fun w => windowNormOK w ((2:Int)^72)) = true
  simp only [List.all_cons, List.all_nil, Bool.true_and, window13_00_data_cap,window13_02_data_cap,window13_04_data_cap,window13_06_data_cap,window13_08_data_cap,window13_10_data_cap,window13_12_data_cap,window13_14_data_cap]
theorem bounded : tablesBounded tables ((2:Int)^72) = true := by
  simp only [tablesBounded, tables, List.all_cons, List.all_nil, Bool.true_and, dataBound00,dataBound01,dataBound02,dataBound03,dataBound04,dataBound05,dataBound06,dataBound07,dataBound08,dataBound09,dataBound10,dataBound11,dataBound12,dataBound13]
#print axioms bounded

end Jacobson.Certificate.UniversalVariance.IntegerTables

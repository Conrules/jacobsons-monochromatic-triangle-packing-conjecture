import Jacobson.UniversalVarianceIntegerTables.Grids00
import Jacobson.UniversalVarianceIntegerTables.Grids03
import Jacobson.UniversalVarianceIntegerTables.Grids04
import Jacobson.UniversalVarianceIntegerTables.Grids05
import Jacobson.CertificateWindowNormCheck

namespace Jacobson.Certificate.UniversalVariance.IntegerTables
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem window00_00_data_cap : windowNormOK window00_00 ((2:Int)^72) = true := by decide +kernel
theorem window00_04_data_cap : windowNormOK window00_04 ((2:Int)^72) = true := by decide +kernel
theorem window03_00_data_cap : windowNormOK window03_00 ((2:Int)^72) = true := by decide +kernel
theorem window03_02_data_cap : windowNormOK window03_02 ((2:Int)^72) = true := by decide +kernel
theorem window03_04_data_cap : windowNormOK window03_04 ((2:Int)^72) = true := by decide +kernel
theorem window03_06_data_cap : windowNormOK window03_06 ((2:Int)^72) = true := by decide +kernel
theorem window03_08_data_cap : windowNormOK window03_08 ((2:Int)^72) = true := by decide +kernel
theorem window03_10_data_cap : windowNormOK window03_10 ((2:Int)^72) = true := by decide +kernel
theorem window03_12_data_cap : windowNormOK window03_12 ((2:Int)^72) = true := by decide +kernel
theorem window03_14_data_cap : windowNormOK window03_14 ((2:Int)^72) = true := by decide +kernel
theorem window04_00_data_cap : windowNormOK window04_00 ((2:Int)^72) = true := by decide +kernel
theorem window04_02_data_cap : windowNormOK window04_02 ((2:Int)^72) = true := by decide +kernel
theorem window04_04_data_cap : windowNormOK window04_04 ((2:Int)^72) = true := by decide +kernel
theorem window04_06_data_cap : windowNormOK window04_06 ((2:Int)^72) = true := by decide +kernel
theorem window04_08_data_cap : windowNormOK window04_08 ((2:Int)^72) = true := by decide +kernel
theorem window04_10_data_cap : windowNormOK window04_10 ((2:Int)^72) = true := by decide +kernel
theorem window04_12_data_cap : windowNormOK window04_12 ((2:Int)^72) = true := by decide +kernel
theorem window04_14_data_cap : windowNormOK window04_14 ((2:Int)^72) = true := by decide +kernel
theorem window05_00_data_cap : windowNormOK window05_00 ((2:Int)^72) = true := by decide +kernel
theorem window05_02_data_cap : windowNormOK window05_02 ((2:Int)^72) = true := by decide +kernel
theorem window05_04_data_cap : windowNormOK window05_04 ((2:Int)^72) = true := by decide +kernel
theorem window05_06_data_cap : windowNormOK window05_06 ((2:Int)^72) = true := by decide +kernel
theorem window05_08_data_cap : windowNormOK window05_08 ((2:Int)^72) = true := by decide +kernel
theorem window05_10_data_cap : windowNormOK window05_10 ((2:Int)^72) = true := by decide +kernel
theorem window05_12_data_cap : windowNormOK window05_12 ((2:Int)^72) = true := by decide +kernel
theorem window05_14_data_cap : windowNormOK window05_14 ((2:Int)^72) = true := by decide +kernel

end Jacobson.Certificate.UniversalVariance.IntegerTables

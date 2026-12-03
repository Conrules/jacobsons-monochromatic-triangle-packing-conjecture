import Jacobson.CertificateUniversalVarianceRootGroups
import Jacobson.UniversalVarianceIntegerTables.Grids00
import Jacobson.UniversalVarianceIntegerTables.Grids01
import Jacobson.UniversalVarianceIntegerTables.Grids02
import Jacobson.UniversalVarianceIntegerTables.Grids03
import Jacobson.UniversalVarianceIntegerTables.Grids04
import Jacobson.UniversalVarianceIntegerTables.Grids05
import Jacobson.UniversalVarianceIntegerTables.Grids06
import Jacobson.UniversalVarianceIntegerTables.Grids07
import Jacobson.UniversalVarianceIntegerTables.Grids08
import Jacobson.UniversalVarianceIntegerTables.Grids09
import Jacobson.UniversalVarianceIntegerTables.Grids10
import Jacobson.UniversalVarianceIntegerTables.Grids11
import Jacobson.UniversalVarianceIntegerTables.Grids12
import Jacobson.UniversalVarianceIntegerTables.Grids13

namespace Jacobson.Certificate.UniversalVariance.IntegerTables
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def table00 : StateTable := ⟨NumericalData.group00.layout, NumericalData.group00.rootMask, [window00_00,window00_04]⟩
noncomputable def table01 : StateTable := ⟨NumericalData.group01.layout, NumericalData.group01.rootMask, [window01_00,window01_01,window01_02,window01_03,window01_04,window01_05,window01_06,window01_07,window01_08,window01_09,window01_10,window01_11,window01_12,window01_13,window01_14,window01_15,window01_16,window01_17,window01_18,window01_19,window01_20,window01_21,window01_22,window01_23,window01_24,window01_25,window01_26,window01_27,window01_28,window01_29,window01_30,window01_31]⟩
noncomputable def table02 : StateTable := ⟨NumericalData.group02.layout, NumericalData.group02.rootMask, [window02_00,window02_01,window02_02,window02_03,window02_04,window02_05,window02_06,window02_07,window02_08,window02_09,window02_10,window02_11,window02_12,window02_13,window02_14,window02_15,window02_16,window02_17,window02_18,window02_19,window02_20,window02_21,window02_22,window02_23,window02_24,window02_25,window02_26,window02_27,window02_28,window02_29,window02_30,window02_31]⟩
noncomputable def table03 : StateTable := ⟨NumericalData.group03.layout, NumericalData.group03.rootMask, [window03_00,window03_02,window03_04,window03_06,window03_08,window03_10,window03_12,window03_14]⟩
noncomputable def table04 : StateTable := ⟨NumericalData.group04.layout, NumericalData.group04.rootMask, [window04_00,window04_02,window04_04,window04_06,window04_08,window04_10,window04_12,window04_14]⟩
noncomputable def table05 : StateTable := ⟨NumericalData.group05.layout, NumericalData.group05.rootMask, [window05_00,window05_02,window05_04,window05_06,window05_08,window05_10,window05_12,window05_14]⟩
noncomputable def table06 : StateTable := ⟨NumericalData.group06.layout, NumericalData.group06.rootMask, [window06_00,window06_02,window06_04,window06_06,window06_08,window06_10,window06_12,window06_14]⟩
noncomputable def table07 : StateTable := ⟨NumericalData.group07.layout, NumericalData.group07.rootMask, [window07_00,window07_02,window07_04,window07_06,window07_08,window07_10,window07_12,window07_14]⟩
noncomputable def table08 : StateTable := ⟨NumericalData.group08.layout, NumericalData.group08.rootMask, [window08_00,window08_02,window08_04,window08_06,window08_08,window08_10,window08_12,window08_14]⟩
noncomputable def table09 : StateTable := ⟨NumericalData.group09.layout, NumericalData.group09.rootMask, [window09_00,window09_02,window09_04,window09_06,window09_08,window09_10,window09_12,window09_14]⟩
noncomputable def table10 : StateTable := ⟨NumericalData.group10.layout, NumericalData.group10.rootMask, [window10_00,window10_02,window10_04,window10_06,window10_08,window10_10,window10_12,window10_14]⟩
noncomputable def table11 : StateTable := ⟨NumericalData.group11.layout, NumericalData.group11.rootMask, [window11_00,window11_02,window11_04,window11_06,window11_08,window11_10,window11_12,window11_14]⟩
noncomputable def table12 : StateTable := ⟨NumericalData.group12.layout, NumericalData.group12.rootMask, [window12_00,window12_02,window12_04,window12_06,window12_08,window12_10,window12_12,window12_14]⟩
noncomputable def table13 : StateTable := ⟨NumericalData.group13.layout, NumericalData.group13.rootMask, [window13_00,window13_02,window13_04,window13_06,window13_08,window13_10,window13_12,window13_14]⟩
noncomputable def tables : List StateTable := [table00,table01,table02,table03,table04,table05,table06,table07,table08,table09,table10,table11,table12,table13]

end Jacobson.Certificate.UniversalVariance.IntegerTables

import Jacobson.CertificateRepresentativeCellsKernel
import Jacobson.UniversalVarianceIntegerTables.Grids01
import Jacobson.CertificateUniversalVarianceRootGroups
import Jacobson.UniversalVarianceIntegerMixedStates.IndexOrder01
import Jacobson.UniversalVarianceIntegerMixedStates.Entry01

namespace Jacobson.Certificate.UniversalVariance.RepresentativeChecks
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open IntegerTables IntegerMixedStates
noncomputable def isolatedTable01 : StateTable := ⟨NumericalData.group01.layout, NumericalData.group01.rootMask, [window01_00,window01_01,window01_02,window01_03,window01_04,window01_05,window01_06,window01_07,window01_08,window01_09,window01_10,window01_11,window01_12,window01_13,window01_14,window01_15,window01_16,window01_17,window01_18,window01_19,window01_20,window01_21,window01_22,window01_23,window01_24,window01_25,window01_26,window01_27,window01_28,window01_29,window01_30,window01_31]⟩

end Jacobson.Certificate.UniversalVariance.RepresentativeChecks

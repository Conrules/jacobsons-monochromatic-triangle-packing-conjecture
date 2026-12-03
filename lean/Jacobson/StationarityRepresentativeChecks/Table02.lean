import Jacobson.CertificateRepresentativeCellsKernel
import Jacobson.StationarityIntegerTables.Grids02
import Jacobson.CertificateStationarityRootGroups
import Jacobson.StationarityIntegerMixedStates.IndexOrder02
import Jacobson.StationarityIntegerMixedStates.Entry02

namespace Jacobson.Certificate.Stationarity.RepresentativeChecks
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open IntegerTables IntegerMixedStates
noncomputable def isolatedTable02 : StateTable := ⟨NumericalData.group02.layout, NumericalData.group02.rootMask, [window02_00,window02_01,window02_02,window02_03,window02_04,window02_05,window02_06,window02_07,window02_08,window02_09,window02_10,window02_11,window02_12,window02_13,window02_14,window02_15,window02_16,window02_17,window02_18,window02_19,window02_20,window02_21,window02_22,window02_23,window02_24,window02_25,window02_26,window02_27,window02_28,window02_29,window02_30,window02_31]⟩

end Jacobson.Certificate.Stationarity.RepresentativeChecks

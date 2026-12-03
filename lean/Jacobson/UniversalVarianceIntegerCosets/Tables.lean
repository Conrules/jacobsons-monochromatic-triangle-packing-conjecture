import Jacobson.UniversalVarianceIntegerTables.Tables

namespace Jacobson.Certificate.UniversalVariance.IntegerCosets
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def tables0 : List StateTable := [IntegerTables.table00]
noncomputable def tables2 : List StateTable := [IntegerTables.table01,IntegerTables.table02]
noncomputable def tables4 : List StateTable := [IntegerTables.table03,IntegerTables.table04,IntegerTables.table05,IntegerTables.table06,IntegerTables.table07,IntegerTables.table08,IntegerTables.table09,IntegerTables.table10,IntegerTables.table11,IntegerTables.table12,IntegerTables.table13]
theorem tables_split : IntegerTables.tables = tables0 ++ tables2 ++ tables4 := rfl

end Jacobson.Certificate.UniversalVariance.IntegerCosets

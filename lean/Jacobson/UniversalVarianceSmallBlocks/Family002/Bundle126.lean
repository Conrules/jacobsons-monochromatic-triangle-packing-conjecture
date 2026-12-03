import Jacobson.UniversalVarianceSmallBlocks.Family002.GroundCell
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points126
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points132
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points138
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points144
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points150
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points156
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points162

namespace Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002.Batched
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open IntegerMixedStates
def points126 : List (Nat × Nat) := [(12,21),(12,22),(12,23),(12,28),(12,29),(12,31)]
private theorem true126 : represents (12,21) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 12 21) (computed 12 21) = true
  rw [show IntegerTables.table02.atCodes 12 21 = expected126 from rfl]
  exact point126
private theorem true127 : represents (12,22) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 12 22) (computed 12 22) = true
  rw [show IntegerTables.table02.atCodes 12 22 = expected127 from rfl]
  exact point127
private theorem true128 : represents (12,23) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 12 23) (computed 12 23) = true
  rw [show IntegerTables.table02.atCodes 12 23 = expected128 from rfl]
  exact point128
private theorem true129 : represents (12,28) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 12 28) (computed 12 28) = true
  rw [show IntegerTables.table02.atCodes 12 28 = expected129 from rfl]
  exact point129
private theorem true130 : represents (12,29) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 12 29) (computed 12 29) = true
  rw [show IntegerTables.table02.atCodes 12 29 = expected130 from rfl]
  exact point130
private theorem true131 : represents (12,31) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 12 31) (computed 12 31) = true
  rw [show IntegerTables.table02.atCodes 12 31 = expected131 from rfl]
  exact point131
theorem part126 : points126.all represents = true := by
  simp only [points126,List.all_cons,List.all_nil,Bool.and_self,true126,true127,true128,true129,true130,true131]
def points132 : List (Nat × Nat) := [(13,13),(13,15),(13,16),(13,17),(13,19),(13,20)]
private theorem true132 : represents (13,13) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 13 13) (computed 13 13) = true
  rw [show IntegerTables.table02.atCodes 13 13 = expected132 from rfl]
  exact point132
private theorem true133 : represents (13,15) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 13 15) (computed 13 15) = true
  rw [show IntegerTables.table02.atCodes 13 15 = expected133 from rfl]
  exact point133
private theorem true134 : represents (13,16) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 13 16) (computed 13 16) = true
  rw [show IntegerTables.table02.atCodes 13 16 = expected134 from rfl]
  exact point134
private theorem true135 : represents (13,17) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 13 17) (computed 13 17) = true
  rw [show IntegerTables.table02.atCodes 13 17 = expected135 from rfl]
  exact point135
private theorem true136 : represents (13,19) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 13 19) (computed 13 19) = true
  rw [show IntegerTables.table02.atCodes 13 19 = expected136 from rfl]
  exact point136
private theorem true137 : represents (13,20) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 13 20) (computed 13 20) = true
  rw [show IntegerTables.table02.atCodes 13 20 = expected137 from rfl]
  exact point137
theorem part132 : points132.all represents = true := by
  simp only [points132,List.all_cons,List.all_nil,Bool.and_self,true132,true133,true134,true135,true136,true137]
def points138 : List (Nat × Nat) := [(13,21),(13,22),(13,23),(13,28),(13,29),(13,31)]
private theorem true138 : represents (13,21) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 13 21) (computed 13 21) = true
  rw [show IntegerTables.table02.atCodes 13 21 = expected138 from rfl]
  exact point138
private theorem true139 : represents (13,22) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 13 22) (computed 13 22) = true
  rw [show IntegerTables.table02.atCodes 13 22 = expected139 from rfl]
  exact point139
private theorem true140 : represents (13,23) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 13 23) (computed 13 23) = true
  rw [show IntegerTables.table02.atCodes 13 23 = expected140 from rfl]
  exact point140
private theorem true141 : represents (13,28) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 13 28) (computed 13 28) = true
  rw [show IntegerTables.table02.atCodes 13 28 = expected141 from rfl]
  exact point141
private theorem true142 : represents (13,29) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 13 29) (computed 13 29) = true
  rw [show IntegerTables.table02.atCodes 13 29 = expected142 from rfl]
  exact point142
private theorem true143 : represents (13,31) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 13 31) (computed 13 31) = true
  rw [show IntegerTables.table02.atCodes 13 31 = expected143 from rfl]
  exact point143
theorem part138 : points138.all represents = true := by
  simp only [points138,List.all_cons,List.all_nil,Bool.and_self,true138,true139,true140,true141,true142,true143]
def points144 : List (Nat × Nat) := [(15,15),(15,16),(15,17),(15,19),(15,20),(15,21)]
private theorem true144 : represents (15,15) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 15 15) (computed 15 15) = true
  rw [show IntegerTables.table02.atCodes 15 15 = expected144 from rfl]
  exact point144
private theorem true145 : represents (15,16) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 15 16) (computed 15 16) = true
  rw [show IntegerTables.table02.atCodes 15 16 = expected145 from rfl]
  exact point145
private theorem true146 : represents (15,17) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 15 17) (computed 15 17) = true
  rw [show IntegerTables.table02.atCodes 15 17 = expected146 from rfl]
  exact point146
private theorem true147 : represents (15,19) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 15 19) (computed 15 19) = true
  rw [show IntegerTables.table02.atCodes 15 19 = expected147 from rfl]
  exact point147
private theorem true148 : represents (15,20) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 15 20) (computed 15 20) = true
  rw [show IntegerTables.table02.atCodes 15 20 = expected148 from rfl]
  exact point148
private theorem true149 : represents (15,21) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 15 21) (computed 15 21) = true
  rw [show IntegerTables.table02.atCodes 15 21 = expected149 from rfl]
  exact point149
theorem part144 : points144.all represents = true := by
  simp only [points144,List.all_cons,List.all_nil,Bool.and_self,true144,true145,true146,true147,true148,true149]
def points150 : List (Nat × Nat) := [(15,22),(15,23),(15,28),(15,29),(15,31),(16,16)]
private theorem true150 : represents (15,22) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 15 22) (computed 15 22) = true
  rw [show IntegerTables.table02.atCodes 15 22 = expected150 from rfl]
  exact point150
private theorem true151 : represents (15,23) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 15 23) (computed 15 23) = true
  rw [show IntegerTables.table02.atCodes 15 23 = expected151 from rfl]
  exact point151
private theorem true152 : represents (15,28) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 15 28) (computed 15 28) = true
  rw [show IntegerTables.table02.atCodes 15 28 = expected152 from rfl]
  exact point152
private theorem true153 : represents (15,29) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 15 29) (computed 15 29) = true
  rw [show IntegerTables.table02.atCodes 15 29 = expected153 from rfl]
  exact point153
private theorem true154 : represents (15,31) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 15 31) (computed 15 31) = true
  rw [show IntegerTables.table02.atCodes 15 31 = expected154 from rfl]
  exact point154
private theorem true155 : represents (16,16) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 16 16) (computed 16 16) = true
  rw [show IntegerTables.table02.atCodes 16 16 = expected155 from rfl]
  exact point155
theorem part150 : points150.all represents = true := by
  simp only [points150,List.all_cons,List.all_nil,Bool.and_self,true150,true151,true152,true153,true154,true155]
def points156 : List (Nat × Nat) := [(16,17),(16,19),(16,20),(16,21),(16,22),(16,23)]
private theorem true156 : represents (16,17) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 16 17) (computed 16 17) = true
  rw [show IntegerTables.table02.atCodes 16 17 = expected156 from rfl]
  exact point156
private theorem true157 : represents (16,19) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 16 19) (computed 16 19) = true
  rw [show IntegerTables.table02.atCodes 16 19 = expected157 from rfl]
  exact point157
private theorem true158 : represents (16,20) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 16 20) (computed 16 20) = true
  rw [show IntegerTables.table02.atCodes 16 20 = expected158 from rfl]
  exact point158
private theorem true159 : represents (16,21) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 16 21) (computed 16 21) = true
  rw [show IntegerTables.table02.atCodes 16 21 = expected159 from rfl]
  exact point159
private theorem true160 : represents (16,22) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 16 22) (computed 16 22) = true
  rw [show IntegerTables.table02.atCodes 16 22 = expected160 from rfl]
  exact point160
private theorem true161 : represents (16,23) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 16 23) (computed 16 23) = true
  rw [show IntegerTables.table02.atCodes 16 23 = expected161 from rfl]
  exact point161
theorem part156 : points156.all represents = true := by
  simp only [points156,List.all_cons,List.all_nil,Bool.and_self,true156,true157,true158,true159,true160,true161]
def points162 : List (Nat × Nat) := [(16,28),(16,29),(16,31),(17,17),(17,19),(17,20)]
private theorem true162 : represents (16,28) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 16 28) (computed 16 28) = true
  rw [show IntegerTables.table02.atCodes 16 28 = expected162 from rfl]
  exact point162
private theorem true163 : represents (16,29) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 16 29) (computed 16 29) = true
  rw [show IntegerTables.table02.atCodes 16 29 = expected163 from rfl]
  exact point163
private theorem true164 : represents (16,31) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 16 31) (computed 16 31) = true
  rw [show IntegerTables.table02.atCodes 16 31 = expected164 from rfl]
  exact point164
private theorem true165 : represents (17,17) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 17 17) (computed 17 17) = true
  rw [show IntegerTables.table02.atCodes 17 17 = expected165 from rfl]
  exact point165
private theorem true166 : represents (17,19) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 17 19) (computed 17 19) = true
  rw [show IntegerTables.table02.atCodes 17 19 = expected166 from rfl]
  exact point166
private theorem true167 : represents (17,20) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 17 20) (computed 17 20) = true
  rw [show IntegerTables.table02.atCodes 17 20 = expected167 from rfl]
  exact point167
theorem part162 : points162.all represents = true := by
  simp only [points162,List.all_cons,List.all_nil,Bool.and_self,true162,true163,true164,true165,true166,true167]

end Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002.Batched

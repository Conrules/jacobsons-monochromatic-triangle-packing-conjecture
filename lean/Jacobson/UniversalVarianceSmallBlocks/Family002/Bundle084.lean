import Jacobson.UniversalVarianceSmallBlocks.Family002.GroundCell
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points084
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points090
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points096
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points102
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points108
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points114
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points120

namespace Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002.Batched
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open IntegerMixedStates
def points084 : List (Nat × Nat) := [(5,21),(5,22),(5,23),(5,28),(5,29),(5,31)]
private theorem true084 : represents (5,21) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 5 21) (computed 5 21) = true
  rw [show IntegerTables.table02.atCodes 5 21 = expected084 from rfl]
  exact point084
private theorem true085 : represents (5,22) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 5 22) (computed 5 22) = true
  rw [show IntegerTables.table02.atCodes 5 22 = expected085 from rfl]
  exact point085
private theorem true086 : represents (5,23) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 5 23) (computed 5 23) = true
  rw [show IntegerTables.table02.atCodes 5 23 = expected086 from rfl]
  exact point086
private theorem true087 : represents (5,28) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 5 28) (computed 5 28) = true
  rw [show IntegerTables.table02.atCodes 5 28 = expected087 from rfl]
  exact point087
private theorem true088 : represents (5,29) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 5 29) (computed 5 29) = true
  rw [show IntegerTables.table02.atCodes 5 29 = expected088 from rfl]
  exact point088
private theorem true089 : represents (5,31) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 5 31) (computed 5 31) = true
  rw [show IntegerTables.table02.atCodes 5 31 = expected089 from rfl]
  exact point089
theorem part084 : points084.all represents = true := by
  simp only [points084,List.all_cons,List.all_nil,Bool.and_self,true084,true085,true086,true087,true088,true089]
def points090 : List (Nat × Nat) := [(6,6),(6,7),(6,12),(6,13),(6,15),(6,16)]
private theorem true090 : represents (6,6) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 6 6) (computed 6 6) = true
  rw [show IntegerTables.table02.atCodes 6 6 = expected090 from rfl]
  exact point090
private theorem true091 : represents (6,7) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 6 7) (computed 6 7) = true
  rw [show IntegerTables.table02.atCodes 6 7 = expected091 from rfl]
  exact point091
private theorem true092 : represents (6,12) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 6 12) (computed 6 12) = true
  rw [show IntegerTables.table02.atCodes 6 12 = expected092 from rfl]
  exact point092
private theorem true093 : represents (6,13) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 6 13) (computed 6 13) = true
  rw [show IntegerTables.table02.atCodes 6 13 = expected093 from rfl]
  exact point093
private theorem true094 : represents (6,15) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 6 15) (computed 6 15) = true
  rw [show IntegerTables.table02.atCodes 6 15 = expected094 from rfl]
  exact point094
private theorem true095 : represents (6,16) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 6 16) (computed 6 16) = true
  rw [show IntegerTables.table02.atCodes 6 16 = expected095 from rfl]
  exact point095
theorem part090 : points090.all represents = true := by
  simp only [points090,List.all_cons,List.all_nil,Bool.and_self,true090,true091,true092,true093,true094,true095]
def points096 : List (Nat × Nat) := [(6,17),(6,19),(6,20),(6,21),(6,22),(6,23)]
private theorem true096 : represents (6,17) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 6 17) (computed 6 17) = true
  rw [show IntegerTables.table02.atCodes 6 17 = expected096 from rfl]
  exact point096
private theorem true097 : represents (6,19) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 6 19) (computed 6 19) = true
  rw [show IntegerTables.table02.atCodes 6 19 = expected097 from rfl]
  exact point097
private theorem true098 : represents (6,20) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 6 20) (computed 6 20) = true
  rw [show IntegerTables.table02.atCodes 6 20 = expected098 from rfl]
  exact point098
private theorem true099 : represents (6,21) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 6 21) (computed 6 21) = true
  rw [show IntegerTables.table02.atCodes 6 21 = expected099 from rfl]
  exact point099
private theorem true100 : represents (6,22) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 6 22) (computed 6 22) = true
  rw [show IntegerTables.table02.atCodes 6 22 = expected100 from rfl]
  exact point100
private theorem true101 : represents (6,23) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 6 23) (computed 6 23) = true
  rw [show IntegerTables.table02.atCodes 6 23 = expected101 from rfl]
  exact point101
theorem part096 : points096.all represents = true := by
  simp only [points096,List.all_cons,List.all_nil,Bool.and_self,true096,true097,true098,true099,true100,true101]
def points102 : List (Nat × Nat) := [(6,28),(6,29),(6,31),(7,7),(7,12),(7,13)]
private theorem true102 : represents (6,28) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 6 28) (computed 6 28) = true
  rw [show IntegerTables.table02.atCodes 6 28 = expected102 from rfl]
  exact point102
private theorem true103 : represents (6,29) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 6 29) (computed 6 29) = true
  rw [show IntegerTables.table02.atCodes 6 29 = expected103 from rfl]
  exact point103
private theorem true104 : represents (6,31) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 6 31) (computed 6 31) = true
  rw [show IntegerTables.table02.atCodes 6 31 = expected104 from rfl]
  exact point104
private theorem true105 : represents (7,7) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 7 7) (computed 7 7) = true
  rw [show IntegerTables.table02.atCodes 7 7 = expected105 from rfl]
  exact point105
private theorem true106 : represents (7,12) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 7 12) (computed 7 12) = true
  rw [show IntegerTables.table02.atCodes 7 12 = expected106 from rfl]
  exact point106
private theorem true107 : represents (7,13) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 7 13) (computed 7 13) = true
  rw [show IntegerTables.table02.atCodes 7 13 = expected107 from rfl]
  exact point107
theorem part102 : points102.all represents = true := by
  simp only [points102,List.all_cons,List.all_nil,Bool.and_self,true102,true103,true104,true105,true106,true107]
def points108 : List (Nat × Nat) := [(7,15),(7,16),(7,17),(7,19),(7,20),(7,21)]
private theorem true108 : represents (7,15) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 7 15) (computed 7 15) = true
  rw [show IntegerTables.table02.atCodes 7 15 = expected108 from rfl]
  exact point108
private theorem true109 : represents (7,16) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 7 16) (computed 7 16) = true
  rw [show IntegerTables.table02.atCodes 7 16 = expected109 from rfl]
  exact point109
private theorem true110 : represents (7,17) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 7 17) (computed 7 17) = true
  rw [show IntegerTables.table02.atCodes 7 17 = expected110 from rfl]
  exact point110
private theorem true111 : represents (7,19) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 7 19) (computed 7 19) = true
  rw [show IntegerTables.table02.atCodes 7 19 = expected111 from rfl]
  exact point111
private theorem true112 : represents (7,20) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 7 20) (computed 7 20) = true
  rw [show IntegerTables.table02.atCodes 7 20 = expected112 from rfl]
  exact point112
private theorem true113 : represents (7,21) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 7 21) (computed 7 21) = true
  rw [show IntegerTables.table02.atCodes 7 21 = expected113 from rfl]
  exact point113
theorem part108 : points108.all represents = true := by
  simp only [points108,List.all_cons,List.all_nil,Bool.and_self,true108,true109,true110,true111,true112,true113]
def points114 : List (Nat × Nat) := [(7,22),(7,23),(7,28),(7,29),(7,31),(12,12)]
private theorem true114 : represents (7,22) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 7 22) (computed 7 22) = true
  rw [show IntegerTables.table02.atCodes 7 22 = expected114 from rfl]
  exact point114
private theorem true115 : represents (7,23) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 7 23) (computed 7 23) = true
  rw [show IntegerTables.table02.atCodes 7 23 = expected115 from rfl]
  exact point115
private theorem true116 : represents (7,28) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 7 28) (computed 7 28) = true
  rw [show IntegerTables.table02.atCodes 7 28 = expected116 from rfl]
  exact point116
private theorem true117 : represents (7,29) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 7 29) (computed 7 29) = true
  rw [show IntegerTables.table02.atCodes 7 29 = expected117 from rfl]
  exact point117
private theorem true118 : represents (7,31) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 7 31) (computed 7 31) = true
  rw [show IntegerTables.table02.atCodes 7 31 = expected118 from rfl]
  exact point118
private theorem true119 : represents (12,12) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 12 12) (computed 12 12) = true
  rw [show IntegerTables.table02.atCodes 12 12 = expected119 from rfl]
  exact point119
theorem part114 : points114.all represents = true := by
  simp only [points114,List.all_cons,List.all_nil,Bool.and_self,true114,true115,true116,true117,true118,true119]
def points120 : List (Nat × Nat) := [(12,13),(12,15),(12,16),(12,17),(12,19),(12,20)]
private theorem true120 : represents (12,13) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 12 13) (computed 12 13) = true
  rw [show IntegerTables.table02.atCodes 12 13 = expected120 from rfl]
  exact point120
private theorem true121 : represents (12,15) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 12 15) (computed 12 15) = true
  rw [show IntegerTables.table02.atCodes 12 15 = expected121 from rfl]
  exact point121
private theorem true122 : represents (12,16) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 12 16) (computed 12 16) = true
  rw [show IntegerTables.table02.atCodes 12 16 = expected122 from rfl]
  exact point122
private theorem true123 : represents (12,17) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 12 17) (computed 12 17) = true
  rw [show IntegerTables.table02.atCodes 12 17 = expected123 from rfl]
  exact point123
private theorem true124 : represents (12,19) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 12 19) (computed 12 19) = true
  rw [show IntegerTables.table02.atCodes 12 19 = expected124 from rfl]
  exact point124
private theorem true125 : represents (12,20) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 12 20) (computed 12 20) = true
  rw [show IntegerTables.table02.atCodes 12 20 = expected125 from rfl]
  exact point125
theorem part120 : points120.all represents = true := by
  simp only [points120,List.all_cons,List.all_nil,Bool.and_self,true120,true121,true122,true123,true124,true125]

end Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002.Batched

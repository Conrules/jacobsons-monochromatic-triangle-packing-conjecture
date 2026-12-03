import Jacobson.UniversalVarianceSmallBlocks.Family002.GroundCell
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points168
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points174
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points180
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points186
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points192
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points198
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points204

namespace Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002.Batched
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open IntegerMixedStates
def points168 : List (Nat × Nat) := [(17,21),(17,22),(17,23),(17,28),(17,29),(17,31)]
private theorem true168 : represents (17,21) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 17 21) (computed 17 21) = true
  rw [show IntegerTables.table02.atCodes 17 21 = expected168 from rfl]
  exact point168
private theorem true169 : represents (17,22) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 17 22) (computed 17 22) = true
  rw [show IntegerTables.table02.atCodes 17 22 = expected169 from rfl]
  exact point169
private theorem true170 : represents (17,23) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 17 23) (computed 17 23) = true
  rw [show IntegerTables.table02.atCodes 17 23 = expected170 from rfl]
  exact point170
private theorem true171 : represents (17,28) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 17 28) (computed 17 28) = true
  rw [show IntegerTables.table02.atCodes 17 28 = expected171 from rfl]
  exact point171
private theorem true172 : represents (17,29) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 17 29) (computed 17 29) = true
  rw [show IntegerTables.table02.atCodes 17 29 = expected172 from rfl]
  exact point172
private theorem true173 : represents (17,31) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 17 31) (computed 17 31) = true
  rw [show IntegerTables.table02.atCodes 17 31 = expected173 from rfl]
  exact point173
theorem part168 : points168.all represents = true := by
  simp only [points168,List.all_cons,List.all_nil,Bool.and_self,true168,true169,true170,true171,true172,true173]
def points174 : List (Nat × Nat) := [(19,19),(19,20),(19,21),(19,22),(19,23),(19,28)]
private theorem true174 : represents (19,19) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 19 19) (computed 19 19) = true
  rw [show IntegerTables.table02.atCodes 19 19 = expected174 from rfl]
  exact point174
private theorem true175 : represents (19,20) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 19 20) (computed 19 20) = true
  rw [show IntegerTables.table02.atCodes 19 20 = expected175 from rfl]
  exact point175
private theorem true176 : represents (19,21) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 19 21) (computed 19 21) = true
  rw [show IntegerTables.table02.atCodes 19 21 = expected176 from rfl]
  exact point176
private theorem true177 : represents (19,22) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 19 22) (computed 19 22) = true
  rw [show IntegerTables.table02.atCodes 19 22 = expected177 from rfl]
  exact point177
private theorem true178 : represents (19,23) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 19 23) (computed 19 23) = true
  rw [show IntegerTables.table02.atCodes 19 23 = expected178 from rfl]
  exact point178
private theorem true179 : represents (19,28) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 19 28) (computed 19 28) = true
  rw [show IntegerTables.table02.atCodes 19 28 = expected179 from rfl]
  exact point179
theorem part174 : points174.all represents = true := by
  simp only [points174,List.all_cons,List.all_nil,Bool.and_self,true174,true175,true176,true177,true178,true179]
def points180 : List (Nat × Nat) := [(19,29),(19,31),(20,20),(20,21),(20,22),(20,23)]
private theorem true180 : represents (19,29) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 19 29) (computed 19 29) = true
  rw [show IntegerTables.table02.atCodes 19 29 = expected180 from rfl]
  exact point180
private theorem true181 : represents (19,31) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 19 31) (computed 19 31) = true
  rw [show IntegerTables.table02.atCodes 19 31 = expected181 from rfl]
  exact point181
private theorem true182 : represents (20,20) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 20 20) (computed 20 20) = true
  rw [show IntegerTables.table02.atCodes 20 20 = expected182 from rfl]
  exact point182
private theorem true183 : represents (20,21) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 20 21) (computed 20 21) = true
  rw [show IntegerTables.table02.atCodes 20 21 = expected183 from rfl]
  exact point183
private theorem true184 : represents (20,22) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 20 22) (computed 20 22) = true
  rw [show IntegerTables.table02.atCodes 20 22 = expected184 from rfl]
  exact point184
private theorem true185 : represents (20,23) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 20 23) (computed 20 23) = true
  rw [show IntegerTables.table02.atCodes 20 23 = expected185 from rfl]
  exact point185
theorem part180 : points180.all represents = true := by
  simp only [points180,List.all_cons,List.all_nil,Bool.and_self,true180,true181,true182,true183,true184,true185]
def points186 : List (Nat × Nat) := [(20,28),(20,29),(20,31),(21,21),(21,22),(21,23)]
private theorem true186 : represents (20,28) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 20 28) (computed 20 28) = true
  rw [show IntegerTables.table02.atCodes 20 28 = expected186 from rfl]
  exact point186
private theorem true187 : represents (20,29) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 20 29) (computed 20 29) = true
  rw [show IntegerTables.table02.atCodes 20 29 = expected187 from rfl]
  exact point187
private theorem true188 : represents (20,31) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 20 31) (computed 20 31) = true
  rw [show IntegerTables.table02.atCodes 20 31 = expected188 from rfl]
  exact point188
private theorem true189 : represents (21,21) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 21 21) (computed 21 21) = true
  rw [show IntegerTables.table02.atCodes 21 21 = expected189 from rfl]
  exact point189
private theorem true190 : represents (21,22) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 21 22) (computed 21 22) = true
  rw [show IntegerTables.table02.atCodes 21 22 = expected190 from rfl]
  exact point190
private theorem true191 : represents (21,23) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 21 23) (computed 21 23) = true
  rw [show IntegerTables.table02.atCodes 21 23 = expected191 from rfl]
  exact point191
theorem part186 : points186.all represents = true := by
  simp only [points186,List.all_cons,List.all_nil,Bool.and_self,true186,true187,true188,true189,true190,true191]
def points192 : List (Nat × Nat) := [(21,28),(21,29),(21,31),(22,22),(22,23),(22,28)]
private theorem true192 : represents (21,28) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 21 28) (computed 21 28) = true
  rw [show IntegerTables.table02.atCodes 21 28 = expected192 from rfl]
  exact point192
private theorem true193 : represents (21,29) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 21 29) (computed 21 29) = true
  rw [show IntegerTables.table02.atCodes 21 29 = expected193 from rfl]
  exact point193
private theorem true194 : represents (21,31) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 21 31) (computed 21 31) = true
  rw [show IntegerTables.table02.atCodes 21 31 = expected194 from rfl]
  exact point194
private theorem true195 : represents (22,22) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 22 22) (computed 22 22) = true
  rw [show IntegerTables.table02.atCodes 22 22 = expected195 from rfl]
  exact point195
private theorem true196 : represents (22,23) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 22 23) (computed 22 23) = true
  rw [show IntegerTables.table02.atCodes 22 23 = expected196 from rfl]
  exact point196
private theorem true197 : represents (22,28) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 22 28) (computed 22 28) = true
  rw [show IntegerTables.table02.atCodes 22 28 = expected197 from rfl]
  exact point197
theorem part192 : points192.all represents = true := by
  simp only [points192,List.all_cons,List.all_nil,Bool.and_self,true192,true193,true194,true195,true196,true197]
def points198 : List (Nat × Nat) := [(22,29),(22,31),(23,23),(23,28),(23,29),(23,31)]
private theorem true198 : represents (22,29) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 22 29) (computed 22 29) = true
  rw [show IntegerTables.table02.atCodes 22 29 = expected198 from rfl]
  exact point198
private theorem true199 : represents (22,31) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 22 31) (computed 22 31) = true
  rw [show IntegerTables.table02.atCodes 22 31 = expected199 from rfl]
  exact point199
private theorem true200 : represents (23,23) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 23 23) (computed 23 23) = true
  rw [show IntegerTables.table02.atCodes 23 23 = expected200 from rfl]
  exact point200
private theorem true201 : represents (23,28) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 23 28) (computed 23 28) = true
  rw [show IntegerTables.table02.atCodes 23 28 = expected201 from rfl]
  exact point201
private theorem true202 : represents (23,29) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 23 29) (computed 23 29) = true
  rw [show IntegerTables.table02.atCodes 23 29 = expected202 from rfl]
  exact point202
private theorem true203 : represents (23,31) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 23 31) (computed 23 31) = true
  rw [show IntegerTables.table02.atCodes 23 31 = expected203 from rfl]
  exact point203
theorem part198 : points198.all represents = true := by
  simp only [points198,List.all_cons,List.all_nil,Bool.and_self,true198,true199,true200,true201,true202,true203]
def points204 : List (Nat × Nat) := [(28,28),(28,29),(28,31),(29,29),(29,31),(31,31)]
private theorem true204 : represents (28,28) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 28 28) (computed 28 28) = true
  rw [show IntegerTables.table02.atCodes 28 28 = expected204 from rfl]
  exact point204
private theorem true205 : represents (28,29) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 28 29) (computed 28 29) = true
  rw [show IntegerTables.table02.atCodes 28 29 = expected205 from rfl]
  exact point205
private theorem true206 : represents (28,31) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 28 31) (computed 28 31) = true
  rw [show IntegerTables.table02.atCodes 28 31 = expected206 from rfl]
  exact point206
private theorem true207 : represents (29,29) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 29 29) (computed 29 29) = true
  rw [show IntegerTables.table02.atCodes 29 29 = expected207 from rfl]
  exact point207
private theorem true208 : represents (29,31) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 29 31) (computed 29 31) = true
  rw [show IntegerTables.table02.atCodes 29 31 = expected208 from rfl]
  exact point208
private theorem true209 : represents (31,31) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 31 31) (computed 31 31) = true
  rw [show IntegerTables.table02.atCodes 31 31 = expected209 from rfl]
  exact point209
theorem part204 : points204.all represents = true := by
  simp only [points204,List.all_cons,List.all_nil,Bool.and_self,true204,true205,true206,true207,true208,true209]

end Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002.Batched

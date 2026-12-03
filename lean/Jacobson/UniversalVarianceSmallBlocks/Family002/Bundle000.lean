import Jacobson.UniversalVarianceSmallBlocks.Family002.GroundCell
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points000
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points006
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points012
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points018
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points024
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points030
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points036

namespace Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002.Batched
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open IntegerMixedStates
def points000 : List (Nat × Nat) := [(0,0),(0,1),(0,3),(0,4),(0,5),(0,6)]
private theorem true000 : represents (0,0) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 0 0) (computed 0 0) = true
  rw [show IntegerTables.table02.atCodes 0 0 = expected000 from rfl]
  exact point000
private theorem true001 : represents (0,1) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 0 1) (computed 0 1) = true
  rw [show IntegerTables.table02.atCodes 0 1 = expected001 from rfl]
  exact point001
private theorem true002 : represents (0,3) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 0 3) (computed 0 3) = true
  rw [show IntegerTables.table02.atCodes 0 3 = expected002 from rfl]
  exact point002
private theorem true003 : represents (0,4) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 0 4) (computed 0 4) = true
  rw [show IntegerTables.table02.atCodes 0 4 = expected003 from rfl]
  exact point003
private theorem true004 : represents (0,5) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 0 5) (computed 0 5) = true
  rw [show IntegerTables.table02.atCodes 0 5 = expected004 from rfl]
  exact point004
private theorem true005 : represents (0,6) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 0 6) (computed 0 6) = true
  rw [show IntegerTables.table02.atCodes 0 6 = expected005 from rfl]
  exact point005
theorem part000 : points000.all represents = true := by
  simp only [points000,List.all_cons,List.all_nil,Bool.and_self,true000,true001,true002,true003,true004,true005]
def points006 : List (Nat × Nat) := [(0,7),(0,12),(0,13),(0,15),(0,16),(0,17)]
private theorem true006 : represents (0,7) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 0 7) (computed 0 7) = true
  rw [show IntegerTables.table02.atCodes 0 7 = expected006 from rfl]
  exact point006
private theorem true007 : represents (0,12) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 0 12) (computed 0 12) = true
  rw [show IntegerTables.table02.atCodes 0 12 = expected007 from rfl]
  exact point007
private theorem true008 : represents (0,13) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 0 13) (computed 0 13) = true
  rw [show IntegerTables.table02.atCodes 0 13 = expected008 from rfl]
  exact point008
private theorem true009 : represents (0,15) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 0 15) (computed 0 15) = true
  rw [show IntegerTables.table02.atCodes 0 15 = expected009 from rfl]
  exact point009
private theorem true010 : represents (0,16) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 0 16) (computed 0 16) = true
  rw [show IntegerTables.table02.atCodes 0 16 = expected010 from rfl]
  exact point010
private theorem true011 : represents (0,17) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 0 17) (computed 0 17) = true
  rw [show IntegerTables.table02.atCodes 0 17 = expected011 from rfl]
  exact point011
theorem part006 : points006.all represents = true := by
  simp only [points006,List.all_cons,List.all_nil,Bool.and_self,true006,true007,true008,true009,true010,true011]
def points012 : List (Nat × Nat) := [(0,19),(0,20),(0,21),(0,22),(0,23),(0,28)]
private theorem true012 : represents (0,19) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 0 19) (computed 0 19) = true
  rw [show IntegerTables.table02.atCodes 0 19 = expected012 from rfl]
  exact point012
private theorem true013 : represents (0,20) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 0 20) (computed 0 20) = true
  rw [show IntegerTables.table02.atCodes 0 20 = expected013 from rfl]
  exact point013
private theorem true014 : represents (0,21) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 0 21) (computed 0 21) = true
  rw [show IntegerTables.table02.atCodes 0 21 = expected014 from rfl]
  exact point014
private theorem true015 : represents (0,22) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 0 22) (computed 0 22) = true
  rw [show IntegerTables.table02.atCodes 0 22 = expected015 from rfl]
  exact point015
private theorem true016 : represents (0,23) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 0 23) (computed 0 23) = true
  rw [show IntegerTables.table02.atCodes 0 23 = expected016 from rfl]
  exact point016
private theorem true017 : represents (0,28) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 0 28) (computed 0 28) = true
  rw [show IntegerTables.table02.atCodes 0 28 = expected017 from rfl]
  exact point017
theorem part012 : points012.all represents = true := by
  simp only [points012,List.all_cons,List.all_nil,Bool.and_self,true012,true013,true014,true015,true016,true017]
def points018 : List (Nat × Nat) := [(0,29),(0,31),(1,1),(1,3),(1,4),(1,5)]
private theorem true018 : represents (0,29) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 0 29) (computed 0 29) = true
  rw [show IntegerTables.table02.atCodes 0 29 = expected018 from rfl]
  exact point018
private theorem true019 : represents (0,31) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 0 31) (computed 0 31) = true
  rw [show IntegerTables.table02.atCodes 0 31 = expected019 from rfl]
  exact point019
private theorem true020 : represents (1,1) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 1 1) (computed 1 1) = true
  rw [show IntegerTables.table02.atCodes 1 1 = expected020 from rfl]
  exact point020
private theorem true021 : represents (1,3) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 1 3) (computed 1 3) = true
  rw [show IntegerTables.table02.atCodes 1 3 = expected021 from rfl]
  exact point021
private theorem true022 : represents (1,4) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 1 4) (computed 1 4) = true
  rw [show IntegerTables.table02.atCodes 1 4 = expected022 from rfl]
  exact point022
private theorem true023 : represents (1,5) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 1 5) (computed 1 5) = true
  rw [show IntegerTables.table02.atCodes 1 5 = expected023 from rfl]
  exact point023
theorem part018 : points018.all represents = true := by
  simp only [points018,List.all_cons,List.all_nil,Bool.and_self,true018,true019,true020,true021,true022,true023]
def points024 : List (Nat × Nat) := [(1,6),(1,7),(1,12),(1,13),(1,15),(1,16)]
private theorem true024 : represents (1,6) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 1 6) (computed 1 6) = true
  rw [show IntegerTables.table02.atCodes 1 6 = expected024 from rfl]
  exact point024
private theorem true025 : represents (1,7) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 1 7) (computed 1 7) = true
  rw [show IntegerTables.table02.atCodes 1 7 = expected025 from rfl]
  exact point025
private theorem true026 : represents (1,12) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 1 12) (computed 1 12) = true
  rw [show IntegerTables.table02.atCodes 1 12 = expected026 from rfl]
  exact point026
private theorem true027 : represents (1,13) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 1 13) (computed 1 13) = true
  rw [show IntegerTables.table02.atCodes 1 13 = expected027 from rfl]
  exact point027
private theorem true028 : represents (1,15) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 1 15) (computed 1 15) = true
  rw [show IntegerTables.table02.atCodes 1 15 = expected028 from rfl]
  exact point028
private theorem true029 : represents (1,16) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 1 16) (computed 1 16) = true
  rw [show IntegerTables.table02.atCodes 1 16 = expected029 from rfl]
  exact point029
theorem part024 : points024.all represents = true := by
  simp only [points024,List.all_cons,List.all_nil,Bool.and_self,true024,true025,true026,true027,true028,true029]
def points030 : List (Nat × Nat) := [(1,17),(1,19),(1,20),(1,21),(1,22),(1,23)]
private theorem true030 : represents (1,17) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 1 17) (computed 1 17) = true
  rw [show IntegerTables.table02.atCodes 1 17 = expected030 from rfl]
  exact point030
private theorem true031 : represents (1,19) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 1 19) (computed 1 19) = true
  rw [show IntegerTables.table02.atCodes 1 19 = expected031 from rfl]
  exact point031
private theorem true032 : represents (1,20) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 1 20) (computed 1 20) = true
  rw [show IntegerTables.table02.atCodes 1 20 = expected032 from rfl]
  exact point032
private theorem true033 : represents (1,21) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 1 21) (computed 1 21) = true
  rw [show IntegerTables.table02.atCodes 1 21 = expected033 from rfl]
  exact point033
private theorem true034 : represents (1,22) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 1 22) (computed 1 22) = true
  rw [show IntegerTables.table02.atCodes 1 22 = expected034 from rfl]
  exact point034
private theorem true035 : represents (1,23) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 1 23) (computed 1 23) = true
  rw [show IntegerTables.table02.atCodes 1 23 = expected035 from rfl]
  exact point035
theorem part030 : points030.all represents = true := by
  simp only [points030,List.all_cons,List.all_nil,Bool.and_self,true030,true031,true032,true033,true034,true035]
def points036 : List (Nat × Nat) := [(1,28),(1,29),(1,31),(3,3),(3,4),(3,5)]
private theorem true036 : represents (1,28) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 1 28) (computed 1 28) = true
  rw [show IntegerTables.table02.atCodes 1 28 = expected036 from rfl]
  exact point036
private theorem true037 : represents (1,29) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 1 29) (computed 1 29) = true
  rw [show IntegerTables.table02.atCodes 1 29 = expected037 from rfl]
  exact point037
private theorem true038 : represents (1,31) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 1 31) (computed 1 31) = true
  rw [show IntegerTables.table02.atCodes 1 31 = expected038 from rfl]
  exact point038
private theorem true039 : represents (3,3) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 3 3) (computed 3 3) = true
  rw [show IntegerTables.table02.atCodes 3 3 = expected039 from rfl]
  exact point039
private theorem true040 : represents (3,4) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 3 4) (computed 3 4) = true
  rw [show IntegerTables.table02.atCodes 3 4 = expected040 from rfl]
  exact point040
private theorem true041 : represents (3,5) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 3 5) (computed 3 5) = true
  rw [show IntegerTables.table02.atCodes 3 5 = expected041 from rfl]
  exact point041
theorem part036 : points036.all represents = true := by
  simp only [points036,List.all_cons,List.all_nil,Bool.and_self,true036,true037,true038,true039,true040,true041]

end Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002.Batched

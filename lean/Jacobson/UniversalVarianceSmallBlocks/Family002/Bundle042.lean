import Jacobson.UniversalVarianceSmallBlocks.Family002.GroundCell
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points042
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points048
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points054
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points060
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points066
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points072
import Jacobson.UniversalVarianceSmallBlocks.Family002.Points078

namespace Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002.Batched
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open IntegerMixedStates
def points042 : List (Nat × Nat) := [(3,6),(3,7),(3,12),(3,13),(3,15),(3,16)]
private theorem true042 : represents (3,6) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 3 6) (computed 3 6) = true
  rw [show IntegerTables.table02.atCodes 3 6 = expected042 from rfl]
  exact point042
private theorem true043 : represents (3,7) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 3 7) (computed 3 7) = true
  rw [show IntegerTables.table02.atCodes 3 7 = expected043 from rfl]
  exact point043
private theorem true044 : represents (3,12) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 3 12) (computed 3 12) = true
  rw [show IntegerTables.table02.atCodes 3 12 = expected044 from rfl]
  exact point044
private theorem true045 : represents (3,13) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 3 13) (computed 3 13) = true
  rw [show IntegerTables.table02.atCodes 3 13 = expected045 from rfl]
  exact point045
private theorem true046 : represents (3,15) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 3 15) (computed 3 15) = true
  rw [show IntegerTables.table02.atCodes 3 15 = expected046 from rfl]
  exact point046
private theorem true047 : represents (3,16) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 3 16) (computed 3 16) = true
  rw [show IntegerTables.table02.atCodes 3 16 = expected047 from rfl]
  exact point047
theorem part042 : points042.all represents = true := by
  simp only [points042,List.all_cons,List.all_nil,Bool.and_self,true042,true043,true044,true045,true046,true047]
def points048 : List (Nat × Nat) := [(3,17),(3,19),(3,20),(3,21),(3,22),(3,23)]
private theorem true048 : represents (3,17) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 3 17) (computed 3 17) = true
  rw [show IntegerTables.table02.atCodes 3 17 = expected048 from rfl]
  exact point048
private theorem true049 : represents (3,19) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 3 19) (computed 3 19) = true
  rw [show IntegerTables.table02.atCodes 3 19 = expected049 from rfl]
  exact point049
private theorem true050 : represents (3,20) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 3 20) (computed 3 20) = true
  rw [show IntegerTables.table02.atCodes 3 20 = expected050 from rfl]
  exact point050
private theorem true051 : represents (3,21) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 3 21) (computed 3 21) = true
  rw [show IntegerTables.table02.atCodes 3 21 = expected051 from rfl]
  exact point051
private theorem true052 : represents (3,22) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 3 22) (computed 3 22) = true
  rw [show IntegerTables.table02.atCodes 3 22 = expected052 from rfl]
  exact point052
private theorem true053 : represents (3,23) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 3 23) (computed 3 23) = true
  rw [show IntegerTables.table02.atCodes 3 23 = expected053 from rfl]
  exact point053
theorem part048 : points048.all represents = true := by
  simp only [points048,List.all_cons,List.all_nil,Bool.and_self,true048,true049,true050,true051,true052,true053]
def points054 : List (Nat × Nat) := [(3,28),(3,29),(3,31),(4,4),(4,5),(4,6)]
private theorem true054 : represents (3,28) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 3 28) (computed 3 28) = true
  rw [show IntegerTables.table02.atCodes 3 28 = expected054 from rfl]
  exact point054
private theorem true055 : represents (3,29) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 3 29) (computed 3 29) = true
  rw [show IntegerTables.table02.atCodes 3 29 = expected055 from rfl]
  exact point055
private theorem true056 : represents (3,31) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 3 31) (computed 3 31) = true
  rw [show IntegerTables.table02.atCodes 3 31 = expected056 from rfl]
  exact point056
private theorem true057 : represents (4,4) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 4 4) (computed 4 4) = true
  rw [show IntegerTables.table02.atCodes 4 4 = expected057 from rfl]
  exact point057
private theorem true058 : represents (4,5) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 4 5) (computed 4 5) = true
  rw [show IntegerTables.table02.atCodes 4 5 = expected058 from rfl]
  exact point058
private theorem true059 : represents (4,6) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 4 6) (computed 4 6) = true
  rw [show IntegerTables.table02.atCodes 4 6 = expected059 from rfl]
  exact point059
theorem part054 : points054.all represents = true := by
  simp only [points054,List.all_cons,List.all_nil,Bool.and_self,true054,true055,true056,true057,true058,true059]
def points060 : List (Nat × Nat) := [(4,7),(4,12),(4,13),(4,15),(4,16),(4,17)]
private theorem true060 : represents (4,7) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 4 7) (computed 4 7) = true
  rw [show IntegerTables.table02.atCodes 4 7 = expected060 from rfl]
  exact point060
private theorem true061 : represents (4,12) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 4 12) (computed 4 12) = true
  rw [show IntegerTables.table02.atCodes 4 12 = expected061 from rfl]
  exact point061
private theorem true062 : represents (4,13) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 4 13) (computed 4 13) = true
  rw [show IntegerTables.table02.atCodes 4 13 = expected062 from rfl]
  exact point062
private theorem true063 : represents (4,15) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 4 15) (computed 4 15) = true
  rw [show IntegerTables.table02.atCodes 4 15 = expected063 from rfl]
  exact point063
private theorem true064 : represents (4,16) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 4 16) (computed 4 16) = true
  rw [show IntegerTables.table02.atCodes 4 16 = expected064 from rfl]
  exact point064
private theorem true065 : represents (4,17) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 4 17) (computed 4 17) = true
  rw [show IntegerTables.table02.atCodes 4 17 = expected065 from rfl]
  exact point065
theorem part060 : points060.all represents = true := by
  simp only [points060,List.all_cons,List.all_nil,Bool.and_self,true060,true061,true062,true063,true064,true065]
def points066 : List (Nat × Nat) := [(4,19),(4,20),(4,21),(4,22),(4,23),(4,28)]
private theorem true066 : represents (4,19) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 4 19) (computed 4 19) = true
  rw [show IntegerTables.table02.atCodes 4 19 = expected066 from rfl]
  exact point066
private theorem true067 : represents (4,20) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 4 20) (computed 4 20) = true
  rw [show IntegerTables.table02.atCodes 4 20 = expected067 from rfl]
  exact point067
private theorem true068 : represents (4,21) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 4 21) (computed 4 21) = true
  rw [show IntegerTables.table02.atCodes 4 21 = expected068 from rfl]
  exact point068
private theorem true069 : represents (4,22) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 4 22) (computed 4 22) = true
  rw [show IntegerTables.table02.atCodes 4 22 = expected069 from rfl]
  exact point069
private theorem true070 : represents (4,23) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 4 23) (computed 4 23) = true
  rw [show IntegerTables.table02.atCodes 4 23 = expected070 from rfl]
  exact point070
private theorem true071 : represents (4,28) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 4 28) (computed 4 28) = true
  rw [show IntegerTables.table02.atCodes 4 28 = expected071 from rfl]
  exact point071
theorem part066 : points066.all represents = true := by
  simp only [points066,List.all_cons,List.all_nil,Bool.and_self,true066,true067,true068,true069,true070,true071]
def points072 : List (Nat × Nat) := [(4,29),(4,31),(5,5),(5,6),(5,7),(5,12)]
private theorem true072 : represents (4,29) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 4 29) (computed 4 29) = true
  rw [show IntegerTables.table02.atCodes 4 29 = expected072 from rfl]
  exact point072
private theorem true073 : represents (4,31) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 4 31) (computed 4 31) = true
  rw [show IntegerTables.table02.atCodes 4 31 = expected073 from rfl]
  exact point073
private theorem true074 : represents (5,5) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 5 5) (computed 5 5) = true
  rw [show IntegerTables.table02.atCodes 5 5 = expected074 from rfl]
  exact point074
private theorem true075 : represents (5,6) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 5 6) (computed 5 6) = true
  rw [show IntegerTables.table02.atCodes 5 6 = expected075 from rfl]
  exact point075
private theorem true076 : represents (5,7) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 5 7) (computed 5 7) = true
  rw [show IntegerTables.table02.atCodes 5 7 = expected076 from rfl]
  exact point076
private theorem true077 : represents (5,12) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 5 12) (computed 5 12) = true
  rw [show IntegerTables.table02.atCodes 5 12 = expected077 from rfl]
  exact point077
theorem part072 : points072.all represents = true := by
  simp only [points072,List.all_cons,List.all_nil,Bool.and_self,true072,true073,true074,true075,true076,true077]
def points078 : List (Nat × Nat) := [(5,13),(5,15),(5,16),(5,17),(5,19),(5,20)]
private theorem true078 : represents (5,13) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 5 13) (computed 5 13) = true
  rw [show IntegerTables.table02.atCodes 5 13 = expected078 from rfl]
  exact point078
private theorem true079 : represents (5,15) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 5 15) (computed 5 15) = true
  rw [show IntegerTables.table02.atCodes 5 15 = expected079 from rfl]
  exact point079
private theorem true080 : represents (5,16) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 5 16) (computed 5 16) = true
  rw [show IntegerTables.table02.atCodes 5 16 = expected080 from rfl]
  exact point080
private theorem true081 : represents (5,17) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 5 17) (computed 5 17) = true
  rw [show IntegerTables.table02.atCodes 5 17 = expected081 from rfl]
  exact point081
private theorem true082 : represents (5,19) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 5 19) (computed 5 19) = true
  rw [show IntegerTables.table02.atCodes 5 19 = expected082 from rfl]
  exact point082
private theorem true083 : represents (5,20) = true := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes 5 20) (computed 5 20) = true
  rw [show IntegerTables.table02.atCodes 5 20 = expected083 from rfl]
  exact point083
theorem part078 : points078.all represents = true := by
  simp only [points078,List.all_cons,List.all_nil,Bool.and_self,true078,true079,true080,true081,true082,true083]

end Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002.Batched

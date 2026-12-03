import Jacobson.StationarityRepresentativeChecks.Table02

namespace Jacobson.Certificate.Stationarity.RepresentativeChecks.Bulk02
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open IntegerMixedStates

def part02_000 : List (Nat × Nat) := [(0,0),(0,1),(0,3),(0,4),(0,5),(0,6)]
theorem checked02_000 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_000 = true := by decide +kernel
def part02_006 : List (Nat × Nat) := [(0,7),(0,12),(0,13),(0,15),(0,16),(0,17)]
theorem checked02_006 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_006 = true := by decide +kernel
def part02_012 : List (Nat × Nat) := [(0,19),(0,20),(0,21),(0,22),(0,23),(0,28)]
theorem checked02_012 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_012 = true := by decide +kernel
def part02_018 : List (Nat × Nat) := [(0,29),(0,31),(1,1),(1,3),(1,4),(1,5)]
theorem checked02_018 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_018 = true := by decide +kernel
def part02_024 : List (Nat × Nat) := [(1,6),(1,7),(1,12),(1,13),(1,15),(1,16)]
theorem checked02_024 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_024 = true := by decide +kernel
def part02_030 : List (Nat × Nat) := [(1,17),(1,19),(1,20),(1,21),(1,22),(1,23)]
theorem checked02_030 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_030 = true := by decide +kernel
def batch02_000 : List (Nat × Nat) := part02_000 ++ part02_006 ++ part02_012 ++ part02_018 ++ part02_024 ++ part02_030
theorem batch02_000_checked : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 batch02_000 = true := by
  simp only [batch02_000,ActiveIndex.checkPairs_append,Bool.and_self,checked02_000,checked02_006,checked02_012,checked02_018,checked02_024,checked02_030]



def part02_036 : List (Nat × Nat) := [(1,28),(1,29),(1,31),(3,3),(3,4),(3,5)]
theorem checked02_036 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_036 = true := by decide +kernel
def part02_042 : List (Nat × Nat) := [(3,6),(3,7),(3,12),(3,13),(3,15),(3,16)]
theorem checked02_042 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_042 = true := by decide +kernel
def part02_048 : List (Nat × Nat) := [(3,17),(3,19),(3,20),(3,21),(3,22),(3,23)]
theorem checked02_048 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_048 = true := by decide +kernel
def part02_054 : List (Nat × Nat) := [(3,28),(3,29),(3,31),(4,4),(4,5),(4,6)]
theorem checked02_054 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_054 = true := by decide +kernel
def part02_060 : List (Nat × Nat) := [(4,7),(4,12),(4,13),(4,15),(4,16),(4,17)]
theorem checked02_060 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_060 = true := by decide +kernel
def part02_066 : List (Nat × Nat) := [(4,19),(4,20),(4,21),(4,22),(4,23),(4,28)]
theorem checked02_066 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_066 = true := by decide +kernel
def batch02_036 : List (Nat × Nat) := part02_036 ++ part02_042 ++ part02_048 ++ part02_054 ++ part02_060 ++ part02_066
theorem batch02_036_checked : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 batch02_036 = true := by
  simp only [batch02_036,ActiveIndex.checkPairs_append,Bool.and_self,checked02_036,checked02_042,checked02_048,checked02_054,checked02_060,checked02_066]



def part02_072 : List (Nat × Nat) := [(4,29),(4,31),(5,5),(5,6),(5,7),(5,12)]
theorem checked02_072 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_072 = true := by decide +kernel
def part02_078 : List (Nat × Nat) := [(5,13),(5,15),(5,16),(5,17),(5,19),(5,20)]
theorem checked02_078 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_078 = true := by decide +kernel
def part02_084 : List (Nat × Nat) := [(5,21),(5,22),(5,23),(5,28),(5,29),(5,31)]
theorem checked02_084 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_084 = true := by decide +kernel
def part02_090 : List (Nat × Nat) := [(6,6),(6,7),(6,12),(6,13),(6,15),(6,16)]
theorem checked02_090 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_090 = true := by decide +kernel
def part02_096 : List (Nat × Nat) := [(6,17),(6,19),(6,20),(6,21),(6,22),(6,23)]
theorem checked02_096 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_096 = true := by decide +kernel
def part02_102 : List (Nat × Nat) := [(6,28),(6,29),(6,31),(7,7),(7,12),(7,13)]
theorem checked02_102 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_102 = true := by decide +kernel
def batch02_072 : List (Nat × Nat) := part02_072 ++ part02_078 ++ part02_084 ++ part02_090 ++ part02_096 ++ part02_102
theorem batch02_072_checked : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 batch02_072 = true := by
  simp only [batch02_072,ActiveIndex.checkPairs_append,Bool.and_self,checked02_072,checked02_078,checked02_084,checked02_090,checked02_096,checked02_102]



def part02_108 : List (Nat × Nat) := [(7,15),(7,16),(7,17),(7,19),(7,20),(7,21)]
theorem checked02_108 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_108 = true := by decide +kernel
def part02_114 : List (Nat × Nat) := [(7,22),(7,23),(7,28),(7,29),(7,31),(12,12)]
theorem checked02_114 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_114 = true := by decide +kernel
def part02_120 : List (Nat × Nat) := [(12,13),(12,15),(12,16),(12,17),(12,19),(12,20)]
theorem checked02_120 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_120 = true := by decide +kernel
def part02_126 : List (Nat × Nat) := [(12,21),(12,22),(12,23),(12,28),(12,29),(12,31)]
theorem checked02_126 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_126 = true := by decide +kernel
def part02_132 : List (Nat × Nat) := [(13,13),(13,15),(13,16),(13,17),(13,19),(13,20)]
theorem checked02_132 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_132 = true := by decide +kernel
def part02_138 : List (Nat × Nat) := [(13,21),(13,22),(13,23),(13,28),(13,29),(13,31)]
theorem checked02_138 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_138 = true := by decide +kernel
def batch02_108 : List (Nat × Nat) := part02_108 ++ part02_114 ++ part02_120 ++ part02_126 ++ part02_132 ++ part02_138
theorem batch02_108_checked : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 batch02_108 = true := by
  simp only [batch02_108,ActiveIndex.checkPairs_append,Bool.and_self,checked02_108,checked02_114,checked02_120,checked02_126,checked02_132,checked02_138]



def part02_144 : List (Nat × Nat) := [(15,15),(15,16),(15,17),(15,19),(15,20),(15,21)]
theorem checked02_144 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_144 = true := by decide +kernel
def part02_150 : List (Nat × Nat) := [(15,22),(15,23),(15,28),(15,29),(15,31),(16,16)]
theorem checked02_150 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_150 = true := by decide +kernel
def part02_156 : List (Nat × Nat) := [(16,17),(16,19),(16,20),(16,21),(16,22),(16,23)]
theorem checked02_156 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_156 = true := by decide +kernel
def part02_162 : List (Nat × Nat) := [(16,28),(16,29),(16,31),(17,17),(17,19),(17,20)]
theorem checked02_162 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_162 = true := by decide +kernel
def part02_168 : List (Nat × Nat) := [(17,21),(17,22),(17,23),(17,28),(17,29),(17,31)]
theorem checked02_168 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_168 = true := by decide +kernel
def part02_174 : List (Nat × Nat) := [(19,19),(19,20),(19,21),(19,22),(19,23),(19,28)]
theorem checked02_174 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_174 = true := by decide +kernel
def batch02_144 : List (Nat × Nat) := part02_144 ++ part02_150 ++ part02_156 ++ part02_162 ++ part02_168 ++ part02_174
theorem batch02_144_checked : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 batch02_144 = true := by
  simp only [batch02_144,ActiveIndex.checkPairs_append,Bool.and_self,checked02_144,checked02_150,checked02_156,checked02_162,checked02_168,checked02_174]



def part02_180 : List (Nat × Nat) := [(19,29),(19,31),(20,20),(20,21),(20,22),(20,23)]
theorem checked02_180 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_180 = true := by decide +kernel
def part02_186 : List (Nat × Nat) := [(20,28),(20,29),(20,31),(21,21),(21,22),(21,23)]
theorem checked02_186 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_186 = true := by decide +kernel
def part02_192 : List (Nat × Nat) := [(21,28),(21,29),(21,31),(22,22),(22,23),(22,28)]
theorem checked02_192 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_192 = true := by decide +kernel
def part02_198 : List (Nat × Nat) := [(22,29),(22,31),(23,23),(23,28),(23,29),(23,31)]
theorem checked02_198 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_198 = true := by decide +kernel
def part02_204 : List (Nat × Nat) := [(28,28),(28,29),(28,31),(29,29),(29,31),(31,31)]
theorem checked02_204 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 part02_204 = true := by decide +kernel
def batch02_180 : List (Nat × Nat) := part02_180 ++ part02_186 ++ part02_192 ++ part02_198 ++ part02_204
theorem batch02_180_checked : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 batch02_180 = true := by
  simp only [batch02_180,ActiveIndex.checkPairs_append,Bool.and_self,checked02_180,checked02_186,checked02_192,checked02_198,checked02_204]



end Jacobson.Certificate.Stationarity.RepresentativeChecks.Bulk02

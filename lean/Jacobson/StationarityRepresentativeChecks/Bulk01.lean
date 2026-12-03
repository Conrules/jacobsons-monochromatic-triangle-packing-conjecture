import Jacobson.StationarityRepresentativeChecks.Table01

namespace Jacobson.Certificate.Stationarity.RepresentativeChecks.Bulk01
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open IntegerMixedStates

def part01_000 : List (Nat × Nat) := [(0,0),(0,1),(0,3),(0,4),(0,5),(0,6)]
theorem checked01_000 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_000 = true := by decide +kernel
def part01_006 : List (Nat × Nat) := [(0,7),(0,12),(0,13),(0,15),(0,16),(0,17)]
theorem checked01_006 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_006 = true := by decide +kernel
def part01_012 : List (Nat × Nat) := [(0,19),(0,20),(0,21),(0,22),(0,23),(0,28)]
theorem checked01_012 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_012 = true := by decide +kernel
def part01_018 : List (Nat × Nat) := [(0,29),(0,31),(1,1),(1,3),(1,4),(1,5)]
theorem checked01_018 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_018 = true := by decide +kernel
def part01_024 : List (Nat × Nat) := [(1,6),(1,7),(1,12),(1,13),(1,15),(1,16)]
theorem checked01_024 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_024 = true := by decide +kernel
def part01_030 : List (Nat × Nat) := [(1,17),(1,19),(1,20),(1,21),(1,22),(1,23)]
theorem checked01_030 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_030 = true := by decide +kernel
def batch01_000 : List (Nat × Nat) := part01_000 ++ part01_006 ++ part01_012 ++ part01_018 ++ part01_024 ++ part01_030
theorem batch01_000_checked : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 batch01_000 = true := by
  simp only [batch01_000,ActiveIndex.checkPairs_append,Bool.and_self,checked01_000,checked01_006,checked01_012,checked01_018,checked01_024,checked01_030]



def part01_036 : List (Nat × Nat) := [(1,28),(1,29),(1,31),(3,3),(3,4),(3,5)]
theorem checked01_036 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_036 = true := by decide +kernel
def part01_042 : List (Nat × Nat) := [(3,6),(3,7),(3,12),(3,13),(3,15),(3,16)]
theorem checked01_042 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_042 = true := by decide +kernel
def part01_048 : List (Nat × Nat) := [(3,17),(3,19),(3,20),(3,21),(3,22),(3,23)]
theorem checked01_048 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_048 = true := by decide +kernel
def part01_054 : List (Nat × Nat) := [(3,28),(3,29),(3,31),(4,4),(4,5),(4,6)]
theorem checked01_054 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_054 = true := by decide +kernel
def part01_060 : List (Nat × Nat) := [(4,7),(4,12),(4,13),(4,15),(4,16),(4,17)]
theorem checked01_060 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_060 = true := by decide +kernel
def part01_066 : List (Nat × Nat) := [(4,19),(4,20),(4,21),(4,22),(4,23),(4,28)]
theorem checked01_066 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_066 = true := by decide +kernel
def batch01_036 : List (Nat × Nat) := part01_036 ++ part01_042 ++ part01_048 ++ part01_054 ++ part01_060 ++ part01_066
theorem batch01_036_checked : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 batch01_036 = true := by
  simp only [batch01_036,ActiveIndex.checkPairs_append,Bool.and_self,checked01_036,checked01_042,checked01_048,checked01_054,checked01_060,checked01_066]



def part01_072 : List (Nat × Nat) := [(4,29),(4,31),(5,5),(5,6),(5,7),(5,12)]
theorem checked01_072 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_072 = true := by decide +kernel
def part01_078 : List (Nat × Nat) := [(5,13),(5,15),(5,16),(5,17),(5,19),(5,20)]
theorem checked01_078 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_078 = true := by decide +kernel
def part01_084 : List (Nat × Nat) := [(5,21),(5,22),(5,23),(5,28),(5,29),(5,31)]
theorem checked01_084 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_084 = true := by decide +kernel
def part01_090 : List (Nat × Nat) := [(6,6),(6,7),(6,12),(6,13),(6,15),(6,16)]
theorem checked01_090 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_090 = true := by decide +kernel
def part01_096 : List (Nat × Nat) := [(6,17),(6,19),(6,20),(6,21),(6,22),(6,23)]
theorem checked01_096 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_096 = true := by decide +kernel
def part01_102 : List (Nat × Nat) := [(6,28),(6,29),(6,31),(7,7),(7,12),(7,13)]
theorem checked01_102 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_102 = true := by decide +kernel
def batch01_072 : List (Nat × Nat) := part01_072 ++ part01_078 ++ part01_084 ++ part01_090 ++ part01_096 ++ part01_102
theorem batch01_072_checked : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 batch01_072 = true := by
  simp only [batch01_072,ActiveIndex.checkPairs_append,Bool.and_self,checked01_072,checked01_078,checked01_084,checked01_090,checked01_096,checked01_102]



def part01_108 : List (Nat × Nat) := [(7,15),(7,16),(7,17),(7,19),(7,20),(7,21)]
theorem checked01_108 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_108 = true := by decide +kernel
def part01_114 : List (Nat × Nat) := [(7,22),(7,23),(7,28),(7,29),(7,31),(12,12)]
theorem checked01_114 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_114 = true := by decide +kernel
def part01_120 : List (Nat × Nat) := [(12,13),(12,15),(12,16),(12,17),(12,19),(12,20)]
theorem checked01_120 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_120 = true := by decide +kernel
def part01_126 : List (Nat × Nat) := [(12,21),(12,22),(12,23),(12,28),(12,29),(12,31)]
theorem checked01_126 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_126 = true := by decide +kernel
def part01_132 : List (Nat × Nat) := [(13,13),(13,15),(13,16),(13,17),(13,19),(13,20)]
theorem checked01_132 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_132 = true := by decide +kernel
def part01_138 : List (Nat × Nat) := [(13,21),(13,22),(13,23),(13,28),(13,29),(13,31)]
theorem checked01_138 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_138 = true := by decide +kernel
def batch01_108 : List (Nat × Nat) := part01_108 ++ part01_114 ++ part01_120 ++ part01_126 ++ part01_132 ++ part01_138
theorem batch01_108_checked : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 batch01_108 = true := by
  simp only [batch01_108,ActiveIndex.checkPairs_append,Bool.and_self,checked01_108,checked01_114,checked01_120,checked01_126,checked01_132,checked01_138]



def part01_144 : List (Nat × Nat) := [(15,15),(15,16),(15,17),(15,19),(15,20),(15,21)]
theorem checked01_144 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_144 = true := by decide +kernel
def part01_150 : List (Nat × Nat) := [(15,22),(15,23),(15,28),(15,29),(15,31),(16,16)]
theorem checked01_150 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_150 = true := by decide +kernel
def part01_156 : List (Nat × Nat) := [(16,17),(16,19),(16,20),(16,21),(16,22),(16,23)]
theorem checked01_156 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_156 = true := by decide +kernel
def part01_162 : List (Nat × Nat) := [(16,28),(16,29),(16,31),(17,17),(17,19),(17,20)]
theorem checked01_162 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_162 = true := by decide +kernel
def part01_168 : List (Nat × Nat) := [(17,21),(17,22),(17,23),(17,28),(17,29),(17,31)]
theorem checked01_168 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_168 = true := by decide +kernel
def part01_174 : List (Nat × Nat) := [(19,19),(19,20),(19,21),(19,22),(19,23),(19,28)]
theorem checked01_174 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_174 = true := by decide +kernel
def batch01_144 : List (Nat × Nat) := part01_144 ++ part01_150 ++ part01_156 ++ part01_162 ++ part01_168 ++ part01_174
theorem batch01_144_checked : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 batch01_144 = true := by
  simp only [batch01_144,ActiveIndex.checkPairs_append,Bool.and_self,checked01_144,checked01_150,checked01_156,checked01_162,checked01_168,checked01_174]



def part01_180 : List (Nat × Nat) := [(19,29),(19,31),(20,20),(20,21),(20,22),(20,23)]
theorem checked01_180 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_180 = true := by decide +kernel
def part01_186 : List (Nat × Nat) := [(20,28),(20,29),(20,31),(21,21),(21,22),(21,23)]
theorem checked01_186 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_186 = true := by decide +kernel
def part01_192 : List (Nat × Nat) := [(21,28),(21,29),(21,31),(22,22),(22,23),(22,28)]
theorem checked01_192 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_192 = true := by decide +kernel
def part01_198 : List (Nat × Nat) := [(22,29),(22,31),(23,23),(23,28),(23,29),(23,31)]
theorem checked01_198 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_198 = true := by decide +kernel
def part01_204 : List (Nat × Nat) := [(28,28),(28,29),(28,31),(29,29),(29,31),(31,31)]
theorem checked01_204 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 part01_204 = true := by decide +kernel
def batch01_180 : List (Nat × Nat) := part01_180 ++ part01_186 ++ part01_192 ++ part01_198 ++ part01_204
theorem batch01_180_checked : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 batch01_180 = true := by
  simp only [batch01_180,ActiveIndex.checkPairs_append,Bool.and_self,checked01_180,checked01_186,checked01_192,checked01_198,checked01_204]



end Jacobson.Certificate.Stationarity.RepresentativeChecks.Bulk01

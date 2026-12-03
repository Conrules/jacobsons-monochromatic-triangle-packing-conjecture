import Jacobson.UniversalVarianceRepresentativeChecks.Table01

namespace Jacobson.Certificate.UniversalVariance.RepresentativeChecks
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open IntegerMixedStates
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

end Jacobson.Certificate.UniversalVariance.RepresentativeChecks

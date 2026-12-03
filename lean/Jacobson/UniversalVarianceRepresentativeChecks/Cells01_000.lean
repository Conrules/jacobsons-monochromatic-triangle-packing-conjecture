import Jacobson.UniversalVarianceRepresentativeChecks.Table01

namespace Jacobson.Certificate.UniversalVariance.RepresentativeChecks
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

end Jacobson.Certificate.UniversalVariance.RepresentativeChecks

import Jacobson.VarianceFeatureMoves.RoutingData
import Jacobson.CertificateFlagRepresentativeValues

namespace Jacobson.Certificate.VarianceFeatureMoves

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def routing0Row (l : Nat) : Bool := (List.range 8).all fun r => (distance0 l r == 0) || moves0.any fun M => decide (distance0 (attachmentWord M.left l r) (attachmentWord M.right l r) < distance0 l r)
private theorem routing0Part00 : (List.range' 0 2).all routing0Row = true := by decide +kernel
private theorem routing0Part02 : (List.range' 2 2).all routing0Row = true := by decide +kernel
private theorem routing0Part04 : (List.range' 4 2).all routing0Row = true := by decide +kernel
private theorem routing0Part06 : (List.range' 6 2).all routing0Row = true := by decide +kernel
theorem routing0 : checkRouting 8 8 moves0 distance0 = true := by
  change (List.range 8).all routing0Row = true
  rw [show List.range 8 = List.range' 0 2 ++ List.range' 2 2 ++ List.range' 4 2 ++ List.range' 6 2 by decide +kernel]
  simp only [List.all_append, routing0Part00, routing0Part02, routing0Part04, routing0Part06, Bool.and_self]
private def covered0Row (l : Nat) : Bool := (List.range 8).all fun r => (distance0 l r != 0) || representatives0.contains (l,r)
private theorem covered0Part00 : (List.range' 0 2).all covered0Row = true := by decide +kernel
private theorem covered0Part02 : (List.range' 2 2).all covered0Row = true := by decide +kernel
private theorem covered0Part04 : (List.range' 4 2).all covered0Row = true := by decide +kernel
private theorem covered0Part06 : (List.range' 6 2).all covered0Row = true := by decide +kernel
private theorem covered0 : checkRepresentatives 8 8 distance0 representatives0 = true := by
  change (List.range 8).all covered0Row = true
  rw [show List.range 8 = List.range' 0 2 ++ List.range' 2 2 ++ List.range' 4 2 ++ List.range' 6 2 by decide +kernel]
  simp only [List.all_append, covered0Part00, covered0Part02, covered0Part04, covered0Part06, Bool.and_self]
theorem mem_representatives0 {l r : Nat} (hl : l < 8) (hr : r < 8) (hz : distance0 l r = 0) :
    (l,r) ∈ representatives0 := mem_of_zero covered0 hl hr hz

private def routing2Row (l : Nat) : Bool := (List.range 32).all fun r => (distance2 l r == 0) || moves2.any fun M => decide (distance2 (attachmentWord M.left l r) (attachmentWord M.right l r) < distance2 l r)
private theorem routing2Part00 : (List.range' 0 2).all routing2Row = true := by decide +kernel
private theorem routing2Part02 : (List.range' 2 2).all routing2Row = true := by decide +kernel
private theorem routing2Part04 : (List.range' 4 2).all routing2Row = true := by decide +kernel
private theorem routing2Part06 : (List.range' 6 2).all routing2Row = true := by decide +kernel
private theorem routing2Part08 : (List.range' 8 2).all routing2Row = true := by decide +kernel
private theorem routing2Part10 : (List.range' 10 2).all routing2Row = true := by decide +kernel
private theorem routing2Part12 : (List.range' 12 2).all routing2Row = true := by decide +kernel
private theorem routing2Part14 : (List.range' 14 2).all routing2Row = true := by decide +kernel
private theorem routing2Part16 : (List.range' 16 2).all routing2Row = true := by decide +kernel
private theorem routing2Part18 : (List.range' 18 2).all routing2Row = true := by decide +kernel
private theorem routing2Part20 : (List.range' 20 2).all routing2Row = true := by decide +kernel
private theorem routing2Part22 : (List.range' 22 2).all routing2Row = true := by decide +kernel
private theorem routing2Part24 : (List.range' 24 2).all routing2Row = true := by decide +kernel
private theorem routing2Part26 : (List.range' 26 2).all routing2Row = true := by decide +kernel
private theorem routing2Part28 : (List.range' 28 2).all routing2Row = true := by decide +kernel
private theorem routing2Part30 : (List.range' 30 2).all routing2Row = true := by decide +kernel
theorem routing2 : checkRouting 32 32 moves2 distance2 = true := by
  change (List.range 32).all routing2Row = true
  rw [show List.range 32 = List.range' 0 2 ++ List.range' 2 2 ++ List.range' 4 2 ++ List.range' 6 2 ++ List.range' 8 2 ++ List.range' 10 2 ++ List.range' 12 2 ++ List.range' 14 2 ++ List.range' 16 2 ++ List.range' 18 2 ++ List.range' 20 2 ++ List.range' 22 2 ++ List.range' 24 2 ++ List.range' 26 2 ++ List.range' 28 2 ++ List.range' 30 2 by decide +kernel]
  simp only [List.all_append, routing2Part00, routing2Part02, routing2Part04, routing2Part06, routing2Part08, routing2Part10, routing2Part12, routing2Part14, routing2Part16, routing2Part18, routing2Part20, routing2Part22, routing2Part24, routing2Part26, routing2Part28, routing2Part30, Bool.and_self]
private def covered2Row (l : Nat) : Bool := (List.range 32).all fun r => (distance2 l r != 0) || representatives2.contains (l,r)
private theorem covered2Part00 : (List.range' 0 2).all covered2Row = true := by decide +kernel
private theorem covered2Part02 : (List.range' 2 2).all covered2Row = true := by decide +kernel
private theorem covered2Part04 : (List.range' 4 2).all covered2Row = true := by decide +kernel
private theorem covered2Part06 : (List.range' 6 2).all covered2Row = true := by decide +kernel
private theorem covered2Part08 : (List.range' 8 2).all covered2Row = true := by decide +kernel
private theorem covered2Part10 : (List.range' 10 2).all covered2Row = true := by decide +kernel
private theorem covered2Part12 : (List.range' 12 2).all covered2Row = true := by decide +kernel
private theorem covered2Part14 : (List.range' 14 2).all covered2Row = true := by decide +kernel
private theorem covered2Part16 : (List.range' 16 2).all covered2Row = true := by decide +kernel
private theorem covered2Part18 : (List.range' 18 2).all covered2Row = true := by decide +kernel
private theorem covered2Part20 : (List.range' 20 2).all covered2Row = true := by decide +kernel
private theorem covered2Part22 : (List.range' 22 2).all covered2Row = true := by decide +kernel
private theorem covered2Part24 : (List.range' 24 2).all covered2Row = true := by decide +kernel
private theorem covered2Part26 : (List.range' 26 2).all covered2Row = true := by decide +kernel
private theorem covered2Part28 : (List.range' 28 2).all covered2Row = true := by decide +kernel
private theorem covered2Part30 : (List.range' 30 2).all covered2Row = true := by decide +kernel
private theorem covered2 : checkRepresentatives 32 32 distance2 representatives2 = true := by
  change (List.range 32).all covered2Row = true
  rw [show List.range 32 = List.range' 0 2 ++ List.range' 2 2 ++ List.range' 4 2 ++ List.range' 6 2 ++ List.range' 8 2 ++ List.range' 10 2 ++ List.range' 12 2 ++ List.range' 14 2 ++ List.range' 16 2 ++ List.range' 18 2 ++ List.range' 20 2 ++ List.range' 22 2 ++ List.range' 24 2 ++ List.range' 26 2 ++ List.range' 28 2 ++ List.range' 30 2 by decide +kernel]
  simp only [List.all_append, covered2Part00, covered2Part02, covered2Part04, covered2Part06, covered2Part08, covered2Part10, covered2Part12, covered2Part14, covered2Part16, covered2Part18, covered2Part20, covered2Part22, covered2Part24, covered2Part26, covered2Part28, covered2Part30, Bool.and_self]
theorem mem_representatives2 {l r : Nat} (hl : l < 32) (hr : r < 32) (hz : distance2 l r = 0) :
    (l,r) ∈ representatives2 := mem_of_zero covered2 hl hr hz

private def routing4Row (l : Nat) : Bool := (List.range 16).all fun r => (distance4 l r == 0) || moves4.any fun M => decide (distance4 (attachmentWord M.left l r) (attachmentWord M.right l r) < distance4 l r)
private theorem routing4Part00 : (List.range' 0 2).all routing4Row = true := by decide +kernel
private theorem routing4Part02 : (List.range' 2 2).all routing4Row = true := by decide +kernel
private theorem routing4Part04 : (List.range' 4 2).all routing4Row = true := by decide +kernel
private theorem routing4Part06 : (List.range' 6 2).all routing4Row = true := by decide +kernel
private theorem routing4Part08 : (List.range' 8 2).all routing4Row = true := by decide +kernel
private theorem routing4Part10 : (List.range' 10 2).all routing4Row = true := by decide +kernel
private theorem routing4Part12 : (List.range' 12 2).all routing4Row = true := by decide +kernel
private theorem routing4Part14 : (List.range' 14 2).all routing4Row = true := by decide +kernel
theorem routing4 : checkRouting 16 16 moves4 distance4 = true := by
  change (List.range 16).all routing4Row = true
  rw [show List.range 16 = List.range' 0 2 ++ List.range' 2 2 ++ List.range' 4 2 ++ List.range' 6 2 ++ List.range' 8 2 ++ List.range' 10 2 ++ List.range' 12 2 ++ List.range' 14 2 by decide +kernel]
  simp only [List.all_append, routing4Part00, routing4Part02, routing4Part04, routing4Part06, routing4Part08, routing4Part10, routing4Part12, routing4Part14, Bool.and_self]
private def covered4Row (l : Nat) : Bool := (List.range 16).all fun r => (distance4 l r != 0) || representatives4.contains (l,r)
private theorem covered4Part00 : (List.range' 0 2).all covered4Row = true := by decide +kernel
private theorem covered4Part02 : (List.range' 2 2).all covered4Row = true := by decide +kernel
private theorem covered4Part04 : (List.range' 4 2).all covered4Row = true := by decide +kernel
private theorem covered4Part06 : (List.range' 6 2).all covered4Row = true := by decide +kernel
private theorem covered4Part08 : (List.range' 8 2).all covered4Row = true := by decide +kernel
private theorem covered4Part10 : (List.range' 10 2).all covered4Row = true := by decide +kernel
private theorem covered4Part12 : (List.range' 12 2).all covered4Row = true := by decide +kernel
private theorem covered4Part14 : (List.range' 14 2).all covered4Row = true := by decide +kernel
private theorem covered4 : checkRepresentatives 16 16 distance4 representatives4 = true := by
  change (List.range 16).all covered4Row = true
  rw [show List.range 16 = List.range' 0 2 ++ List.range' 2 2 ++ List.range' 4 2 ++ List.range' 6 2 ++ List.range' 8 2 ++ List.range' 10 2 ++ List.range' 12 2 ++ List.range' 14 2 by decide +kernel]
  simp only [List.all_append, covered4Part00, covered4Part02, covered4Part04, covered4Part06, covered4Part08, covered4Part10, covered4Part12, covered4Part14, Bool.and_self]
theorem mem_representatives4 {l r : Nat} (hl : l < 16) (hr : r < 16) (hz : distance4 l r = 0) :
    (l,r) ∈ representatives4 := mem_of_zero covered4 hl hr hz

#print axioms routing2

end Jacobson.Certificate.VarianceFeatureMoves

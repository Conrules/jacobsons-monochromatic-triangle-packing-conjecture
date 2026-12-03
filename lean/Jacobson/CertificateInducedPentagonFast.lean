import Jacobson.CertificateInducedPentagonRows
import Jacobson.CertificateRootedPosePartition060
import Jacobson.EffectiveSupportPentagonPolynomial

/-! The row checker works with the explicit partition of the 720 edge
permutations. Its integer score agrees with the generic labelled score. -/
namespace Jacobson.Certificate.InducedPentagon

open Flags Relabeling Sampling
open RootNumerics.Poses060 (partition partition_exact)

private theorem maskBits_relabel (m : Nat) (p : SixPermutations) :
    maskBits m p = maskBits (Cost.extractMask m (poseOf p).edges.toList) (Equiv.refl _) := by
  funext i j
  by_cases e : i = j
  · subst j
    simp [maskBits]
  · have h := poseOf_edge p e
    rw [← Array.getElem?_toList] at h
    simp only [maskBits, Equiv.refl_apply]
    rw [extractMask_bit _ _ _ _ h]

private theorem rootCode_extract (s : RootSize) (m : Nat) :
    rootCode s (maskBits m (Equiv.refl _)) = Cost.extractMask m s.rootEdges := by
  rw [extractMask_eq_encodeBits]
  cases s <;> rfl

private theorem flankCode_extract (s : RootSize) (m : Nat) (right : Bool) :
    flankCode s (maskBits m (Equiv.refl _)) right = Cost.extractMask m (s.attachmentEdges right) := by
  rw [extractMask_eq_encodeBits]
  cases s <;> cases right <;> rfl

private theorem last_succAbove : ∀ i : Fin 5, (5:Fin 6).succAbove i = i.castSucc := by decide +kernel

private theorem cycleBit_extract (m : Nat) :
    cycleBit (maskBits m (Equiv.refl _)) = lightOmissionBit m 5 := by
  apply Bool.eq_iff_iff.mpr
  simp only [cycleBit, lightOmissionBit, decide_eq_true_eq, omissionEdge, last_succAbove]
  unfold EffectiveSupport.redRegularFive
  have h (i j : Fin 5) :
      (if j=i then (0:ℕ) else if maskBits m (Equiv.refl _) i.castSucc j.castSucc then 1 else 0) =
      if j=i then 0 else if m.testBit (edgeBitIndex i.castSucc j.castSucc) then 1 else 0 := by
    by_cases e : j = i
    · simp [e]
    · simp [e,maskBits,(Fin.castSucc_injective _).ne (Ne.symm e)]
  simp only [h]

private def blockOnMask (b : Block) (m : Nat) : Int :=
  if Cost.extractMask m b.size.rootEdges = b.rootMask then
    b.gramEntry (b.index (Cost.extractMask m (b.size.attachmentEdges false)))
      (b.index (Cost.extractMask m (b.size.attachmentEdges true)))
  else 0

private theorem blockOnMask_eq (b : Block) (m : Nat) :
    blockOnMask b m = b.score (maskBits m (Equiv.refl _)) := by
  simp [blockOnMask, Block.score, rootCode_extract, flankCode_extract]

def Certificate.scoreOnMask (C : Certificate) (m : Nat) : Int :=
  (if lightOmissionBit m 5 then (C.objectiveWeight : Int) else 0) +
    (C.blocks.map fun b => blockOnMask b m).sum

theorem Certificate.scoreOnMask_eq (C : Certificate) (m : Nat) :
    C.scoreOnMask m = C.score (maskBits m (Equiv.refl _)) := by
  simp [Certificate.scoreOnMask, Certificate.score, cycleBit_extract, blockOnMask_eq]

def Certificate.poseBlockScore (C : Certificate) (m : Nat) (poses : List (Array Nat)) : Int :=
  (poses.map fun p => C.scoreOnMask (Cost.extractMask m p.toList)).sum

private theorem sum_flatten_map {A : Type*} (f : A → Int) (L : List (List A)) :
    (L.flatten.map f).sum = (L.map fun a => (a.map f).sum).sum := by
  induction L with
  | nil => rfl
  | cons a tail ih => simp [List.sum_append,Function.comp_def]

theorem Certificate.rowScore_eq_poseBlocks (C : Certificate) (m : Nat) :
    C.rowScore m = (partition.map (C.poseBlockScore m)).sum := by
  rw [show (partition.map (C.poseBlockScore m)).sum = C.poseBlockScore m partition.flatten from
    (sum_flatten_map _ partition).symm, partition_exact]
  simp only [Certificate.rowScore, Certificate.poseBlockScore, Flags.poseEdges, Flags.allPoses,
    List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro p _
  rw [maskBits_relabel m p, Certificate.scoreOnMask_eq]

def Certificate.checkRowsOnMasks (C : Certificate) (masks : List Nat) : Bool :=
  masks.all fun m => (partition.map (C.poseBlockScore m)).sum ≤ C.upper

theorem Certificate.checkRows_eq_onMasks (C : Certificate) (masks : List Nat) :
    C.checkRows masks = C.checkRowsOnMasks masks := by
  simp only [Certificate.checkRows, Certificate.checkRowsOnMasks, Certificate.rowScore_eq_poseBlocks]

end Jacobson.Certificate.InducedPentagon

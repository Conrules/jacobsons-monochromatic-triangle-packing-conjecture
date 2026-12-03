import Jacobson.CertificateCandidateGramCatalogue
import Jacobson.CertificateGramRankArray
import Jacobson.CertificateRootedEntryAgreement
import Jacobson.CertificateRootedFamilyEntry

namespace Jacobson.Certificate.DigitGram

open Flags PackedGram

/-- Each digit encodes one signed integer in zigzag order. -/
def coordinate (width packed index : Nat) : Int :=
  let z := (packed >>> (width * index)) &&& (2^width - 1)
  if z % 2 = 0 then Int.ofNat (z / 2) else -(Int.ofNat ((z+1) / 2))

def entry (width : Nat) (ranks : List Nat) (i j : Nat) : Int :=
  (ranks.map fun r => coordinate width r j * coordinate width r i).sum

private def inflate (d width r : Nat) : RankArray :=
  ⟨1, Array.ofFn (fun i : Fin d => coordinate width r i.val)⟩

private theorem entry_agrees (d width : Nat) (ranks : List Nat) (i j : Fin d) :
    rankArrayEntry (ranks.map (inflate d width)) i.val j.val =
      entry width ranks i.val j.val := by
  unfold rankArrayEntry entry
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  simp [Function.comp_def, inflate, RankArray.entry, Array.getElem?_eq_getElem,
    i.isLt, j.isLt]

theorem psd (d width : Nat) (ranks : List Nat) (v : Fin d → ℝ) :
    0 ≤ matrixValue d (entryCoefficients d (entry width ranks)) v := by
  have valid : ∀ r ∈ ranks.map (inflate d width), r.values.size = d := by
    intro r h
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
    simp [inflate]
  have h := rankArrayEntry_psd d _ valid v
  simpa only [matrixValue, entryCoefficients_get, entry_agrees] using h

def lookups (width : Nat) (rows : Nat → List Nat) : Nat → List Flags.Family → List FamilyLookup
  | _, [] => []
  | g, f :: fs => FamilyLookup.withEntry f (entry width (rows g)) :: lookups width rows (g+1) fs

theorem numerics (width : Nat) (rows : Nat → List Nat) (start : Nat) (fs : List Flags.Family) :
    (lookups width rows start fs).map (fun f => f.family.numerics) =
      fs.map (fun f => f.numerics) := by
  induction fs generalizing start with
  | nil => rfl
  | cons f fs ih =>
    change f.numerics :: _ = f.numerics :: _
    rw [ih (start+1)]

theorem entries (width : Nat) (rows : Nat → List Nat) (start : Nat) (fs : List Flags.Family) :
    RootNumerics.EntriesMatchFrom (fun g => entry width (rows g)) start
      (lookups width rows start fs) := by
  induction fs generalizing start with
  | nil => exact RootNumerics.EntriesMatchFrom.nil _ _
  | cons f fs ih =>
    exact RootNumerics.EntriesMatchFrom.cons (head := FamilyLookup.withEntry f (entry width (rows start)))
      (fun _ _ => rfl) (ih (start+1))

theorem valid (width : Nat) (rows : Nat → List Nat) (start : Nat) (fs : List Flags.Family)
    (shapes : ∀ f ∈ fs, f.factor.usesRootOnly f.scheme.size ∧
      FactorSound f.scheme f.rootMask f.factor) :
    ∀ f ∈ (lookups width rows start fs).map FamilyLookup.family,
      f.factor.usesRootOnly f.scheme.size ∧ FactorSound f.scheme f.rootMask f.factor ∧
      ∀ v, 0 ≤ matrixValue f.dimension f.values.toList v := by
  induction fs generalizing start with
  | nil => simp [lookups]
  | cons f fs ih =>
    intro h hh
    rw [lookups, List.map_cons, List.mem_cons] at hh
    rcases hh with rfl | hh
    · refine ⟨(shapes f List.mem_cons_self).1, (shapes f List.mem_cons_self).2, ?_⟩
      intro v
      simpa only [FamilyLookup.withEntry, List.toList_toArray] using psd f.dimension width (rows start) v
    · exact ih (start+1) (fun x hx => shapes x (List.mem_cons_of_mem f hx)) h hh

#print axioms valid
#print axioms numerics
#print axioms entries

end Jacobson.Certificate.DigitGram

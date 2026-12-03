import Jacobson.CertificateRootedNumericsSemantics

/-! Relate a numerical entry function to an ordered list of certified lookups
by checking each family at its own definition. -/
namespace Jacobson.Certificate.RootNumerics

open Flags

def EntriesMatchFrom (entry : Entry) (start : Nat) (lookups : List FamilyLookup) : Prop :=
  ∀ offset f, lookups[offset]? = some f →
    ∀ i j : Fin f.family.dimension, entry (start + offset) i.val j.val = f.entry i j

theorem EntriesMatchFrom.nil (entry : Entry) (start : Nat) :
    EntriesMatchFrom entry start [] := by
  intro offset f h
  simp at h

theorem EntriesMatchFrom.cons {entry : Entry} {start : Nat} {head : FamilyLookup}
    {tail : List FamilyLookup}
    (hHead : ∀ i j : Fin head.family.dimension, entry start i.val j.val = head.entry i j)
    (hTail : EntriesMatchFrom entry (start + 1) tail) :
    EntriesMatchFrom entry start (head :: tail) := by
  intro offset f h i j
  cases offset with
  | zero =>
    have hf : head = f := Option.some.inj h
    subst f
    simpa only [Nat.add_zero] using hHead i j
  | succ offset =>
    have hout := hTail offset f h i j
    have hadd : start + 1 + offset = start + (offset + 1) := by omega
    simpa only [hadd] using hout

end Jacobson.Certificate.RootNumerics


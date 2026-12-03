import Jacobson.CertificateMaskFeasible

namespace Jacobson.Certificate.Flags

open Sampling

instance : Fintype RootSize where
  elems := {.zero, .two, .four}
  complete r := by cases r <;> decide

def RootSize.rootSlots (size : RootSize) : List Slot :=
  ((List.range size.root).map (Fin.ofNat 21)) ++ size.rootEdges.map edgeNoise

def RootSize.auxSlots (size : RootSize) (right : Bool) : List Slot :=
  ((List.range size.attachment).map fun i =>
    Fin.ofNat 21 (size.sideVertex right (size.root + i))) ++
    (size.attachmentEdges right).map edgeNoise

def RootSize.spareSlots (size : RootSize) : List Slot :=
  (List.finRange 21).filter
    (fun slot => !(size.rootSlots ++ size.auxSlots false ++ size.auxSlots true).contains slot)

abbrev RootSlot (size : RootSize) := Fin size.rootSlots.length
abbrev AuxSlot (size : RootSize) := Fin (size.auxSlots false).length
abbrev SpareSlot (size : RootSize) := Fin size.spareSlots.length
abbrev Layout (size : RootSize) :=
  RootSlot size ⊕ ((AuxSlot size ⊕ AuxSlot size) ⊕ SpareSlot size)

instance (size : RootSize) : NeZero (size.auxSlots false).length :=
  ⟨by cases size <;> decide⟩

def layout (size : RootSize) : Layout size → Slot
  | .inl slot => size.rootSlots[slot.val]?.getD 0
  | .inr (.inl (.inl slot)) => (size.auxSlots false)[slot.val]?.getD 0
  | .inr (.inl (.inr slot)) => (size.auxSlots true)[slot.val]?.getD 0
  | .inr (.inr slot) => size.spareSlots[slot.val]?.getD 0

set_option maxRecDepth 20000 in
theorem layout_bijective : ∀ size, Function.Bijective (layout size) := by
  intro size
  cases size <;> decide

noncomputable def coordinates (size : RootSize) : Layout size ≃ Slot :=
  Equiv.ofBijective (layout size) (layout_bijective size)

def auxSide (size : RootSize) (right : Bool) (slot : AuxSlot size) : Layout size :=
  .inr (.inl (if right then .inr slot else .inl slot))

def rootReference (size : RootSize) (slot : Slot) : Option (RootSlot size) :=
  let i := size.rootSlots.idxOf slot
  if h : i < size.rootSlots.length then some ⟨i,h⟩ else none

def auxReference (size : RootSize) (slot : Slot) : RootSlot size ⊕ AuxSlot size :=
  match rootReference size slot with
  | some i => .inl i
  | none => .inr (Fin.ofNat _ ((size.auxSlots false).idxOf slot))

def route (size : RootSize) (right : Bool) : RootSlot size ⊕ AuxSlot size → Layout size
  | .inl i => .inl i
  | .inr i => auxSide size right i

def rootAddresses (size : RootSize) (edge : Nat) :
    Option (RootSlot size × RootSlot size × RootSlot size) := do
  let a ← rootReference size (firstVertex edge)
  let b ← rootReference size (secondVertex edge)
  let c ← rootReference size (edgeNoise edge)
  pure (a,b,c)

def rootAddressSlots (size : RootSize) (edge : Nat) : Option (Slot × Slot × Slot) :=
  (rootAddresses size edge).map fun (a,b,c) => (layout size (.inl a),layout size (.inl b),layout size (.inl c))

def sideEdge (size : RootSize) (right : Bool) (edge : Nat) : Nat :=
  (size.attachmentEdges right)[(size.attachmentEdges false).idxOf edge]?.getD 0

def markerEdge (size : RootSize) (right : Bool) (edge : Nat) : Nat :=
  if size.rootEdges.contains edge then edge else sideEdge size right edge

def attachmentAddressSlots (size : RootSize) (right : Bool) (edge : Nat) : Slot × Slot × Slot :=
  let read := layout size ∘ route size right ∘ auxReference size
  (read (firstVertex edge), read (secondVertex edge), read (edgeNoise edge))

instance (size : RootSize) (edge : EdgeSlot) :
    Decidable (edge.val ∈ size.rootEdges) := inferInstanceAs (Decidable (_ ∈ _))

private theorem validRootAddress (size : RootSize) :
    ∀ edge : EdgeSlot, edge.val ∈ size.rootEdges →
      rootAddressSlots size edge.val = some (firstVertex edge.val, secondVertex edge.val, edgeNoise edge.val) := by
  cases size <;> decide

instance (size : RootSize) (edge : EdgeSlot) :
    Decidable (edge.val ∈ size.attachmentEdges false) := inferInstanceAs (Decidable (_ ∈ _))

private theorem validSideAddress (size : RootSize) :
    ∀ right (edge : EdgeSlot), edge.val ∈ size.attachmentEdges false →
      attachmentAddressSlots size right edge.val =
        (firstVertex (sideEdge size right edge.val), secondVertex (sideEdge size right edge.val),
          edgeNoise (sideEdge size right edge.val)) := by
  cases size <;> decide

theorem attachmentEdges_lt (size : RootSize) (edge : Nat)
    (occurs : edge ∈ size.attachmentEdges false) : edge < 15 := by
  have h : ((size.attachmentEdges false).all (· < 15)) = true := by
    cases size <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp h _ occurs)

theorem rootEdges_lt (size : RootSize) (edge : Nat)
    (occurs : edge ∈ size.rootEdges) : edge < 15 := by
  have h : (size.rootEdges.all (· < 15)) = true := by cases size <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp h _ occurs)

theorem attachmentEdges_image (size : RootSize) (right : Bool) :
    size.attachmentEdges right = (size.attachmentEdges false).map (sideEdge size right) := by
  cases size <;> cases right <;> decide

theorem markerEdges_image (scheme : Scheme) (right : Bool) :
    scheme.markerEdges right =
      (scheme.markerEdges false).map (markerEdge scheme.size right) := by
  cases scheme with
  | mk size marked indices =>
    change (if marked then size.attachmentEdges right ++ size.rootEdges else []) =
      (if marked then size.attachmentEdges false ++ size.rootEdges else []).map (markerEdge size right)
    cases size <;> cases marked <;> cases right <;> decide

section Seeds

variable {Ω : Type*}

def rootSeed (size : RootSize) (root : RootSlot size → Ω) (edge : Nat) :
    Option (Ω × Ω × Ω) :=
  (rootAddresses size edge).map fun (a,b,c) => (root a,root b,root c)

def attachmentSeed (size : RootSize) (root : RootSlot size → Ω)
    (aux : AuxSlot size → Ω) (edge : Nat) : Ω × Ω × Ω :=
  let read := Sum.elim root aux ∘ auxReference size
  (read (firstVertex edge), read (secondVertex edge), read (edgeNoise edge))

def rootDraw (size : RootSize) (sample : Slot → Ω) : RootSlot size → Ω :=
  fun i => sample (layout size (.inl i))

def auxDraw (size : RootSize) (right : Bool) (sample : Slot → Ω) : AuxSlot size → Ω :=
  fun i => sample (layout size (auxSide size right i))

theorem rootSeed_sample (size : RootSize) (sample : Slot → Ω) (edge : Nat)
    (valid : edge ∈ size.rootEdges) :
    rootSeed size (rootDraw size sample) edge = some (fullSeed sample edge) := by
  have h := validRootAddress size ⟨edge, rootEdges_lt _ _ valid⟩ valid
  have transported := congrArg
    (Option.map (fun (a,b,c) => (sample a,sample b,sample c))) h
  simpa only [rootAddressSlots, Option.map_map, rootSeed, rootDraw, fullSeed, Function.comp_def,
    Option.map_some] using transported

theorem attachmentSeed_sample (size : RootSize) (right : Bool) (sample : Slot → Ω)
    (edge : Nat) (valid : edge ∈ size.attachmentEdges false) :
    attachmentSeed size (rootDraw size sample) (auxDraw size right sample) edge =
      fullSeed sample (sideEdge size right edge) := by
  have h := validSideAddress size right ⟨edge, attachmentEdges_lt _ _ valid⟩ valid
  have transportReference (reference : RootSlot size ⊕ AuxSlot size) :
      Sum.elim (rootDraw size sample) (auxDraw size right sample) reference =
        sample (layout size (route size right reference)) := by
    cases reference <;> rfl
  have outcome := congrArg (fun (a,b,c) => (sample a, sample b, sample c)) h
  simpa only [attachmentSeed, Function.comp_apply, transportReference, attachmentAddressSlots,
    fullSeed] using outcome

end Seeds

end Jacobson.Certificate.Flags

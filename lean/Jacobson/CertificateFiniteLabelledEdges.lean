import Jacobson.CertificateLabelledScore
import Jacobson.FiniteSampler

namespace Jacobson.Certificate.Sampling

open Flags Projected Relabeling MeasureTheory FiniteModel

def vertexSlot (i : Fin 6) : Slot := i.castAdd 15

private theorem edgeSlots :
    ∀ i j : Fin 6, i < j →
      let e := edgeIndex i.val j.val
      e < 15 ∧ firstVertex e = vertexSlot i ∧ secondVertex e = vertexSlot j := by
  decide +kernel

variable {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

theorem hostMask_ordered_edge (M : FiniteModel V) (u : Slot → V) {i j : Fin 6} (h : i < j) :
    (hostMask M.sampler u).testBit (edgeIndex i.val j.val) =
      asBool (M.color (u (vertexSlot i)) (u (vertexSlot j))) := by
  obtain ⟨he,hi,hj⟩ := edgeSlots i j h
  rw [hostMask_testBit _ _ he]
  change asBool (M.color (u (firstVertex (edgeIndex i.val j.val)))
    (u (secondVertex (edgeIndex i.val j.val)))) = _
  rw [hi,hj]

theorem coordinateWeight_ordered_edge (M : FiniteModel V) (u : Slot → V) {i j : Fin 6} (h : i < j) :
    coordinateWeight M.sampler u (edgeIndex i.val j.val) =
      M.weight (u (vertexSlot i)) (u (vertexSlot j)) := by
  obtain ⟨he,hi,hj⟩ := edgeSlots i j h
  rw [coordinateWeight_valid _ _ he]
  change M.weight (u (firstVertex (edgeIndex i.val j.val)))
    (u (secondVertex (edgeIndex i.val j.val))) = _
  rw [hi,hj]

theorem sampler_exchange (M : FiniteModel V) : M.swapColors.sampler = M.sampler.swap := by
  unfold FiniteModel.sampler DecoratedSampler.swap
  congr 1
  funext p
  cases h : M.color p.1 p.2.1 <;>
    simp [FiniteModel.swapColors, FiniteModel.asBool, FiniteModel.other, h]

theorem encodeBits_map_eq_iff {A : Type*} (xs : List A) (f g : A → Bool) :
    encodeBits (xs.map f) = encodeBits (xs.map g) ↔ ∀ x ∈ xs, f x = g x := by
  constructor
  · intro h x hx
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hx
    have b := congrArg (fun m : Nat => m.testBit i) h
    rw [encodeBits_testBit _ _ (by simpa using hi),
        encodeBits_testBit _ _ (by simpa using hi)] at b
    simpa only [List.getElem_map,he] using b
  · intro h
    exact congrArg encodeBits (List.map_congr_left h)

end Jacobson.Certificate.Sampling

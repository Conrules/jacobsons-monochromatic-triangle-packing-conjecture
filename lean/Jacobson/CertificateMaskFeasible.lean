import Jacobson.CertificateFlagFormula
import Jacobson.FiniteSampler

namespace Jacobson.Certificate.Flags

open Projected Orbits Sampling

abbrev Vertex := Fin 6

def position (a b : Vertex) : Nat := edgeIndex a.val b.val

/-- The box and covering inequalities for an integer host mask. -/
structure MaskFeasible (mask : Nat) (weight : Nat → Real) : Prop where
  box : ∀ edge, 0 ≤ weight edge ∧ weight edge ≤ 1
  cover : ∀ (a b c : Vertex), a < b → b < c →
    mask.testBit (position a b) = mask.testBit (position a c) →
    mask.testBit (position a b) = mask.testBit (position b c) →
    1 ≤ weight (position a b) + weight (position a c) + weight (position b c)

private theorem weightedBits {α : Type*} (colored : α → Bool) (positions : List α) (offset : Nat) :
    ((positions.zipIdx offset).map fun (p,j) => if colored p then 2 ^ j else 0).sum =
      2 ^ offset * encodeBits (positions.map colored) := by
  induction positions generalizing offset with
  | nil => simp [encodeBits]
  | cons hd tl ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ih]
    change (if colored hd then 2 ^ offset else 0) +
      2 ^ (offset + 1) * encodeBits (tl.map colored) =
      2 ^ offset * Nat.bit (colored hd) (encodeBits (tl.map colored))
    cases colored hd <;> simp [Nat.bit, pow_succ] <;> ring

private theorem fold_sum {α : Type*} (f : α → Nat) (positions : List α) (init : Nat) :
    positions.foldl (fun acc item => acc + f item) init = init + (positions.map f).sum := by
  induction positions generalizing init with
  | nil => simp
  | cons hd tl ih => simp [ih, Nat.add_assoc]

theorem extractMask_eq_encodeBits (mask : Nat) (positions : List Nat) :
    Cost.extractMask mask positions = encodeBits (positions.map mask.testBit) := by
  unfold Cost.extractMask
  rw [fold_sum, zero_add, weightedBits, pow_zero, one_mul]

theorem extractMask_bit (mask : Nat) (positions : List Nat) (index edge : Nat)
    (selected : positions[index]? = some edge) :
    (Cost.extractMask mask positions).testBit index = mask.testBit edge := by
  obtain ⟨hi, hval⟩ := List.getElem?_eq_some_iff.mp selected
  rw [extractMask_eq_encodeBits, encodeBits_testBit _ _ (by simpa using hi)]
  simp [hval]

private theorem orderedPositions :
    ∀ a b : Vertex, a < b →
      edgeVertices[position a b]? = some (a.val,b.val) ∧
      position a b < 15 ∧
      firstVertex (position a b) = Fin.ofNat 21 a.val ∧
      secondVertex (position a b) = Fin.ofNat 21 b.val := by decide

theorem graphMask_bit (code : String) (a b : Vertex) (ordered : a < b) :
    (Local.graphMask code).testBit (position a b) = graph6Edge code a.val b.val := by
  rcases orderedPositions a b ordered with ⟨lookup, _, _, _⟩
  obtain ⟨inRange, location⟩ := List.getElem?_eq_some_iff.mp lookup
  let flag := fun p : Nat × Nat => graph6Edge code p.1 p.2
  change (((edgeVertices.zipIdx 0).map fun (p,i) =>
    if flag p then 2 ^ i else 0).sum).testBit (position a b) = _
  rw [weightedBits flag edgeVertices 0, pow_zero, one_mul,
    encodeBits_testBit _ _ (by simpa only [List.length_map] using inRange)]
  rw [List.getElem_map, location]

theorem feasibleGraphCode {code : String} {weight : Nat → Real}
    (feasible : MaskFeasible (Local.graphMask code) weight) : Feasible code weight := by
  constructor
  · exact feasible.box
  · intro edges h
    obtain ⟨a, ha, hOuter⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, hMiddle⟩ := List.mem_flatMap.mp hOuter
    obtain ⟨c, hc, hEdges⟩ := List.mem_map.mp hMiddle
    subst edges
    obtain ⟨cpos, hmono⟩ := List.mem_filter.mp hc
    obtain ⟨hbpos, hab⟩ := List.mem_filter.mp hb
    obtain ⟨hcpos, hbc⟩ := List.mem_filter.mp cpos
    let x : Vertex := ⟨a, List.mem_range.mp ha⟩
    let y : Vertex := ⟨b, List.mem_range.mp hbpos⟩
    let z : Vertex := ⟨c, List.mem_range.mp hcpos⟩
    have xy : x < y := of_decide_eq_true hab
    have yz : y < z := of_decide_eq_true hbc
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hmono
    exact feasible.cover x y z xy yz
      (by rw [graphMask_bit code x y xy, graphMask_bit code x z (xy.trans yz)]
          exact beq_iff_eq.mp h₁)
      (by rw [graphMask_bit code x y xy, graphMask_bit code y z yz]
          exact beq_iff_eq.mp h₂)

private theorem samplerWeight_cover {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (M : FiniteModel V) (u : Slot → V)
    (a b c : Vertex) (hab : a < b) (hbc : b < c)
    (h₁ : (hostMask M.sampler u).testBit (position a b) =
      (hostMask M.sampler u).testBit (position a c))
    (h₂ : (hostMask M.sampler u).testBit (position a b) =
      (hostMask M.sampler u).testBit (position b c)) :
    1 ≤ M.sampler.weight (fullSeed u (position a b)) +
      M.sampler.weight (fullSeed u (position a c)) + M.sampler.weight (fullSeed u (position b c)) := by
  have hab' := orderedPositions a b hab
  have hbc' := orderedPositions b c hbc
  have hac' := orderedPositions a c (hab.trans hbc)
  rw [hostMask_testBit M.sampler u hab'.2.1, hostMask_testBit M.sampler u hac'.2.1] at h₁
  rw [hostMask_testBit M.sampler u hab'.2.1, hostMask_testBit M.sampler u hbc'.2.1] at h₂
  have boolInj : Function.Injective FiniteModel.asBool := by
    intro left right h
    cases left <;> cases right <;> simp_all [FiniteModel.asBool]
  simp only [fullSeed, FiniteModel.sampler, hab'.2.2.1, hab'.2.2.2, hac'.2.2.1, hac'.2.2.2,
    hbc'.2.2.1, hbc'.2.2.2] at h₁ h₂ ⊢
  exact M.covers _ _ _ (boolInj h₁) (boolInj h₂)

theorem samplerMaskFeasible {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (M : FiniteModel V) (u : Slot → V) :
    MaskFeasible (hostMask M.sampler u) (fun e => M.sampler.weight (fullSeed u e)) :=
  ⟨fun e => M.sampler.bounded_weight (fullSeed u e), samplerWeight_cover M u⟩

def FactorSound (scheme : Scheme) (rootMask : Nat) (factor : RootFactor) : Prop :=
  ∀ hostMask weight, Cost.extractMask hostMask scheme.size.rootEdges = rootMask →
    MaskFeasible hostMask weight → 0 ≤ polynomialValue weight (factor.poly scheme.size)

theorem FactorSound.plain (scheme : Scheme) (rootMask : Nat) :
    FactorSound scheme rootMask .plain := by
  intro mask weight h feasible
  simp [RootFactor.poly, polynomialValue, monomialValue]

theorem FactorSound.weight (scheme : Scheme) (rootMask edge : Nat) :
    FactorSound scheme rootMask (.weight edge) := by
  intro mask weight h feasible
  simpa [RootFactor.poly, edgeVariable, polynomialValue, monomialValue] using (feasible.box _).1

theorem FactorSound.gap (scheme : Scheme) (rootMask edge : Nat) :
    FactorSound scheme rootMask (.gap edge) := by
  intro mask weight h feasible
  simpa [RootFactor.poly, complement, polynomialValue, monomialValue, sub_eq_add_neg] using
    sub_nonneg.mpr (feasible.box _).2

/-- A rooted triangle multiplier comes with three checked root positions
whose colors agree in the fixed root mask. -/
theorem FactorSound.triangle (scheme : Scheme) (rootMask index : Nat)
    (a b c : Vertex) (hab : a < b) (hbc : b < c) (i j k : Nat)
    (htri : (rootTriangles scheme.size)[index]? =
      some (position a b, position a c, position b c))
    (hi : scheme.size.rootEdges[i]? = some (position a b))
    (hj : scheme.size.rootEdges[j]? = some (position a c))
    (hk : scheme.size.rootEdges[k]? = some (position b c))
    (hcolor₁ : rootMask.testBit i = rootMask.testBit j)
    (hcolor₂ : rootMask.testBit i = rootMask.testBit k) :
    FactorSound scheme rootMask (.triangle index) := by
  intro hostMask weight hroot feasible
  have ha := extractMask_bit hostMask _ i _ hi
  have hb := extractMask_bit hostMask _ j _ hj
  have hc := extractMask_bit hostMask _ k _ hk
  rw [hroot] at ha hb hc
  have cover := feasible.cover a b c hab hbc
    (by rw [← ha, ← hb, hcolor₁]) (by rw [← ha, ← hc, hcolor₂])
  simp [RootFactor.poly, htri, Projected.triangle, polynomialValue, monomialValue]
  linarith

end Jacobson.Certificate.Flags

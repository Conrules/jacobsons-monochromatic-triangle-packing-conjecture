import Jacobson.CertificateTransportSemantics
import Jacobson.CertificateFlagRealization

namespace Jacobson.Certificate.Flags

open Orbits Relabeling Sampling Projected Local MeasureTheory
open scoped BigOperators

def relabelPolynomial (t : Transport) (p : SparsePolynomial) : SparsePolynomial :=
  p.map fun (m,c) => (t.relabelMonomial m,c)

@[simp] theorem relabelPolynomial_value (t : Transport) (p : SparsePolynomial)
    (weight : Nat → Real) :
    polynomialValue weight (relabelPolynomial t p) =
      polynomialValue (fun e => weight (t.edges[e]?.getD 0)) p := by
  unfold polynomialValue relabelPolynomial
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro term _
  rcases term with ⟨m,c⟩
  change (c : Real) * monomialValue weight (sortMonomial (m.map fun e => t.edges[e]?.getD 0)) = _
  rw [monomialValue_sort]
  simp [monomialValue, List.map_map, Function.comp_def]

def orientedRootedPolynomial (families : List Family) (poses : List Transport)
    (mask : Nat) : SparsePolynomial :=
  poses.flatMap fun pose =>
    relabelPolynomial pose (rootedPolynomial families (Cost.extractMask mask pose.edges.toList))

theorem orientedRootedPolynomial_value (families : List Family) (poses : List Transport)
    (mask : Nat) (weight : Nat → Real) :
    polynomialValue weight (orientedRootedPolynomial families poses mask) =
      (poses.map fun pose => polynomialValue (fun e => weight (pose.edges[e]?.getD 0))
        (rootedPolynomial families (Cost.extractMask mask pose.edges.toList))).sum := by
  induction poses with
  | nil => rfl
  | cons pose rest ih =>
    simpa only [orientedRootedPolynomial, List.flatMap_cons, List.map_cons, List.sum_cons,
      polynomialValue_append, relabelPolynomial_value] using congrArg
        (fun x => polynomialValue (fun e => weight (pose.edges[e]?.getD 0))
          (rootedPolynomial families (Cost.extractMask mask pose.edges.toList)) + x) ih

theorem encodeBits_lt (bits : List Bool) : encodeBits bits < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons b tail ih =>
    change Nat.bit b (encodeBits tail) < 2 ^ (tail.length + 1)
    rw [pow_succ]
    cases b <;> simp only [Nat.bit, cond_false, cond_true] <;> omega

theorem hostMask_lt {Ω : Type*} [MeasurableSpace Ω]
    (K : DecoratedSampler Ω) (u : Slot → Ω) : hostMask K u < 32768 := by
  have h := encodeBits_lt ((List.range 15).map fun p => K.color (fullSeed u p))
  simpa only [hostMask, List.length_map, List.length_range, show (2:Nat)^15 = 32768 by decide] using h

theorem graphOfMask_inj {m n : Nat} (hm : m < 32768) (hn : n < 32768)
    (h : graphOfMask m = graphOfMask n) : m = n := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 15
  · obtain ⟨u,v,huv,he⟩ := edges_exhaustive ⟨j,hj⟩
    have heq := congrArg (fun g : SixHosts => g.Adj u v) h
    change (u ≠ v ∧ m.testBit (edgeBitIndex u v) = true) =
      (u ≠ v ∧ n.testBit (edgeBitIndex u v) = true) at heq
    change edgeBitIndex u v = j at he
    rw [he] at heq
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun hm => (heq.mp ⟨ne_of_lt huv, hm⟩).2, fun hn => (heq.mpr ⟨ne_of_lt huv, hn⟩).2⟩
  · have hp : (2:Nat)^15 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (Nat.le_of_not_gt hj)
    rw [show (2:Nat)^15 = 32768 by decide] at hp
    rw [Nat.testBit_eq_false_of_lt (hm.trans_le hp), Nat.testBit_eq_false_of_lt (hn.trans_le hp)]

theorem pullback_graph_ofEdges (pose : Transport) (p : SixPermutations)
    (mapEdges : ∀ {u v : Fin 6}, u ≠ v → pose.edges[edgeBitIndex u v]? =
      some (edgeBitIndex (p u) (p v))) (mask : Nat) :
    relabelHost p
      (graphOfMask (Cost.extractMask mask pose.edges.toList)) = graphOfMask mask := by
  ext a b
  obtain ⟨u,rfl⟩ := p.surjective a
  obtain ⟨v,rfl⟩ := p.surjective b
  change (graphOfMask (Cost.extractMask mask pose.edges.toList)).Adj
      (p.symm (p u)) (p.symm (p v)) ↔ (graphOfMask mask).Adj (p u) (p v)
  simp only [Equiv.symm_apply_apply]
  by_cases h : u = v
  · subst v
    simp
  · have he := mapEdges h
    rw [← Array.getElem?_toList] at he
    have hbit := extractMask_bit mask pose.edges.toList _ _ he
    change (u ≠ v ∧ (Cost.extractMask mask pose.edges.toList).testBit (edgeBitIndex u v) = true) ↔
      (p u ≠ p v ∧ mask.testBit (edgeBitIndex (p u) (p v)) = true)
    change (Cost.extractMask mask pose.edges.toList).testBit (edgeBitIndex u v) =
      mask.testBit (edgeBitIndex (p u) (p v)) at hbit
    rw [hbit]
    exact ⟨fun hn => ⟨p.injective.ne h, hn.2⟩, fun hn => ⟨h, hn.2⟩⟩

theorem pullback_graph (pose : Transport) (accepted : pose.check = true) (mask : Nat) :
    relabelHost (checkedPermutation pose accepted)
      (graphOfMask (Cost.extractMask mask pose.edges.toList)) = graphOfMask mask :=
  pullback_graph_ofEdges pose (checkedPermutation pose accepted) (edgeImage_distinct pose accepted) mask

theorem pullback_mask_lt_ofLength (pose : Transport) (length : pose.edges.toList.length = 15)
    (mask : Nat) :
    Cost.extractMask mask pose.edges.toList < 32768 := by
  rw [extractMask_eq_encodeBits]
  have h := encodeBits_lt (pose.edges.toList.map mask.testBit)
  simpa only [List.length_map, length, show (2:Nat)^15 = 32768 by decide] using h

theorem pullback_mask_lt (pose : Transport) (accepted : pose.check = true) (mask : Nat) :
    Cost.extractMask mask pose.edges.toList < 32768 := by
  apply pullback_mask_lt_ofLength
  rw [← pose.edges_eq accepted, Transport.computedEdges, List.toList_toArray, List.length_map]
  decide

private theorem attachmentEdge_bounds (size : RootSize) (right : Bool) :
    (size.attachmentEdges right).all (· < 15) = true := by
  cases size <;> cases right <;> decide

private theorem nonemptyFeatures_edges (scheme : Scheme) (dimension mask : Nat) (right : Bool) :
    ∀ term ∈ scheme.flagFeatures dimension mask right, ∀ e ∈ term.2, e < 15 := by
  intro term ht e he
  unfold Scheme.flagFeatures at ht
  obtain ⟨⟨m,idx⟩, hidx, hmm⟩ := List.mem_filterMap.mp ht
  simp only at hmm
  split at hmm
  · simp only [Option.some.injEq] at hmm
    rw [← hmm] at he
    have hmon := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hidx)
    rcases List.mem_cons.mp hmon with empty | nonempty
    · simp [empty] at he
    · obtain ⟨edge, hmark, heq⟩ := List.mem_map.mp nonempty
      simp only [← heq, List.mem_singleton] at he
      subst e
      by_cases h : scheme.marked = true
      · simp only [Scheme.markerEdges, h, ↓reduceIte, List.mem_append] at hmark
        exact hmark.elim
          (fun hh => of_decide_eq_true (List.all_eq_true.mp (attachmentEdge_bounds _ _) _ hh))
          (rootEdges_lt _ _)
      · simp [Scheme.markerEdges, h] at hmark
  · simp at hmm

private theorem pairTerms_edges (matrix : Array Int) (left right : List (Feature n))
    (hl : ∀ term ∈ left, ∀ e ∈ term.2, e < 15)
    (hr : ∀ term ∈ right, ∀ e ∈ term.2, e < 15) :
    ∀ term ∈ pairTerms matrix left right, ∀ e ∈ term.1, e < 15 := by
  intro term ht e he
  obtain ⟨⟨j,r⟩, hj, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨⟨i,l⟩, hi, rfl⟩ := List.mem_map.mp ht
  have he' : e ∈ l ++ r := (sortMonomial_perm _).mem_iff.mp he
  exact (List.mem_append.mp he').elim (hl _ hi _) (hr _ hj _)

theorem rootedPolynomial_edges (families : List Family) (mask : Nat)
    (localFactor : ∀ f ∈ families, f.factor.usesRootOnly f.scheme.size) :
    ∀ term ∈ rootedPolynomial families mask, ∀ e ∈ term.1, e < 15 := by
  intro term ht e he
  obtain ⟨family, hf, hterm⟩ := List.mem_flatMap.mp ht
  unfold Family.polynomial at hterm
  split at hterm
  · obtain ⟨⟨m,c⟩, hc, rfl⟩ := List.mem_map.mp hterm
    obtain ⟨⟨l,k⟩, hk, hx⟩ := List.mem_flatMap.mp hc
    obtain ⟨⟨r,b⟩, hb, hh⟩ := List.mem_map.mp hx
    have hm := congrArg Prod.fst hh
    change sortMonomial (l ++ r) = m at hm
    rw [← hm] at he
    have he' : e ∈ l ++ r := (sortMonomial_perm _).mem_iff.mp he
    rcases List.mem_append.mp he' with he' | he'
    · exact rootEdges_lt _ _ (localFactor family hf (l,k) hk e he')
    · exact pairTerms_edges _ _ _ (nonemptyFeatures_edges _ _ _ _)
        (nonemptyFeatures_edges _ _ _ _) _ hb e he'
  · simp at hterm

theorem polynomialValue_agree_on (poly : SparsePolynomial) (first second : Nat → Real)
    (h : ∀ term ∈ poly, ∀ edge ∈ term.1, first edge = second edge) :
    polynomialValue first poly = polynomialValue second poly := by
  unfold polynomialValue
  congr 1
  apply List.map_congr_left
  intro term ht
  rcases term with ⟨m,c⟩
  change (c : Real) * (m.map first).prod = (c : Real) * (m.map second).prod
  rw [List.map_congr_left (h (m,c) ht)]

end Jacobson.Certificate.Flags

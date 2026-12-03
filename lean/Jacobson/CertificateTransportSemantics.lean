import Jacobson.CertificateOrbits
import Jacobson.CertificateRelabeling
import Mathlib.Data.List.Nodup

namespace Jacobson.Certificate.Relabeling

open Orbits Projected
open scoped Sym2

/-- The graph represented by the low fifteen bits in the certificate's
lexicographic edge order. -/
def edgeBitIndex (u v : Fin 6) : Nat :=
  edgeIndex (min u.val v.val) (max u.val v.val)

def graphOfMask (mask : Nat) : SixHosts where
  Adj u v := u ≠ v ∧ mask.testBit (edgeBitIndex u v) = true
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, by simpa [edgeBitIndex, min_comm, max_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem edgeBitIndex_symm (u v : Fin 6) : edgeBitIndex u v = edgeBitIndex v u := by
  simp [edgeBitIndex, min_comm, max_comm]

private theorem ordered_edge_index :
    ∀ u v : Fin 6, u < v →
      edgeBitIndex u v ∈ edgeIndices ∧ edgeVertices[edgeBitIndex u v]? = some (u.val, v.val) := by
  decide

theorem edgeVertices_ordered {u v : Fin 6} (h : u < v) :
    edgeVertices[edgeBitIndex u v]? = some (u.val,v.val) :=
  (ordered_edge_index u v h).2

private theorem vertexLength (t : Transport) (checked : t.check = true) :
    t.vertices.length = 6 := by
  simpa only [List.length_range] using (t.vertex_perm checked).length_eq

private def vertex (t : Transport) (checked : t.check = true) (i : Fin 6) : Fin 6 :=
  let hi : i.val < t.vertices.length := by simpa only [vertexLength t checked] using i.isLt
  ⟨t.vertices[i.val]'hi, List.mem_range.mp
    ((t.vertex_perm checked).mem_iff.mp (List.getElem_mem hi))⟩

private theorem vertex_val (t : Transport) (checked : t.check = true) (i : Fin 6) :
    (vertex t checked i).val = t.vertices[i.val]?.getD 0 := by
  rw [List.getElem?_eq_getElem (by simpa only [vertexLength t checked] using i.isLt)]
  rfl

private theorem vertex_bijective (t : Transport) (checked : t.check = true) :
    Function.Bijective (vertex t checked) := by
  constructor
  · intro u v h
    have nd : t.vertices.Nodup := (t.vertex_perm checked).nodup_iff.mpr List.nodup_range
    apply Fin.ext
    apply nd.getElem_inj_iff.mp
    exact congrArg Fin.val h
  · intro i
    have member : i.val ∈ t.vertices :=
      (t.vertex_perm checked).mem_iff.mpr (List.mem_range.mpr i.isLt)
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem member
    have jlt : j < 6 := by simpa only [vertexLength t checked] using hj
    exact ⟨⟨j, jlt⟩, Fin.ext hjv⟩

/-- A checked list of vertex labels gives a genuine permutation of the
six vertices. -/
noncomputable def checkedPermutation (t : Transport) (checked : t.check = true) :
    SixPermutations :=
  Equiv.ofBijective (vertex t checked) (vertex_bijective t checked)

theorem checkedPermutation_apply_val (t : Transport) (checked : t.check = true) (i : Fin 6) :
    (checkedPermutation t checked i).val = t.vertices[i.val]?.getD 0 :=
  vertex_val t checked i

private theorem edgeImage (t : Transport) (checked : t.check = true)
    {u v : Fin 6} (ordered : u < v) :
    t.edges[edgeBitIndex u v]? =
      some (edgeBitIndex (checkedPermutation t checked u) (checkedPermutation t checked v)) := by
  rw [← t.edges_eq checked, Transport.computedEdges, List.getElem?_toArray, List.getElem?_map,
    (ordered_edge_index u v ordered).2]
  simp only [Option.map_some, edgeBitIndex, checkedPermutation, Equiv.ofBijective_apply, vertex_val]

theorem transported_edge_bit (t : Transport) (checked : t.check = true)
    {u v : Fin 6} (distinct : u ≠ v) :
    t.target.testBit (edgeBitIndex (checkedPermutation t checked u) (checkedPermutation t checked v)) =
      (t.source.testBit (edgeBitIndex u v) != t.swapColors) := by
  have forward {a b : Fin 6} (lt : a < b) :
      t.target.testBit (edgeBitIndex (checkedPermutation t checked a) (checkedPermutation t checked b)) =
        (t.source.testBit (edgeBitIndex a b) != t.swapColors) := by
    have ht := t.colors_eq checked (edgeBitIndex a b) (ordered_edge_index a b lt).1
    rw [edgeImage t checked lt, Option.getD_some] at ht
    exact ht.symm
  rcases lt_or_gt_of_ne distinct with lt | gt
  · exact forward lt
  · rw [edgeBitIndex_symm u v,
      edgeBitIndex_symm (checkedPermutation t checked u) (checkedPermutation t checked v)]
    exact forward gt

def optionallySwap (swap : Bool) (host : SixHosts) : SixHosts :=
  if swap then hostᶜ else host

/-- The mask transport implements vertex relabeling and the specified
global color exchange on genuine simple graphs. -/
theorem transported_host (t : Transport) (checked : t.check = true) :
    relabelHost (checkedPermutation t checked) (optionallySwap t.swapColors (graphOfMask t.source)) =
      graphOfMask t.target := by
  let g := checkedPermutation t checked
  ext a b
  obtain ⟨u, rfl⟩ := g.surjective a
  obtain ⟨v, rfl⟩ := g.surjective b
  change (optionallySwap t.swapColors (graphOfMask t.source)).Adj
    (g.symm (g u)) (g.symm (g v)) ↔ (graphOfMask t.target).Adj (g u) (g v)
  simp only [Equiv.symm_apply_apply]
  by_cases same : u = v
  · subst v
    simp
  · have hd : g u ≠ g v := g.injective.ne same
    have hcolor := transported_edge_bit t checked same
    change t.target.testBit (edgeBitIndex (g u) (g v)) = _ at hcolor
    cases hs : t.swapColors <;>
      simp [optionallySwap, hs, graphOfMask, SimpleGraph.compl_adj, same, hd, hcolor]

theorem relabelHost_complement (g : SixPermutations) (a : SixHosts) :
    relabelHost g aᶜ = (relabelHost g a)ᶜ := by
  ext u v
  change g.symm u ≠ g.symm v ∧ ¬ a.Adj (g.symm u) (g.symm v) ↔
    u ≠ v ∧ ¬ a.Adj (g.symm u) (g.symm v)
  exact ⟨fun h => ⟨fun eq => h.1 (congrArg g.symm eq), h.2⟩,
    fun h => ⟨fun eq => h.1 (g.symm.injective eq), h.2⟩⟩

/-- Averaging a moment table with its global red–blue exchange. The table
can come from one already feasible two-fee model and its color reversal. -/
noncomputable def colorAverage {M : Type*} (moment : SixHosts → M → Real) :
    SixHosts → M → Real :=
  fun host m => (moment host m + moment hostᶜ m) / 2

theorem colorAverage_complement {M : Type*} (moment : SixHosts → M → Real)
    (host : SixHosts) (m : M) :
    colorAverage moment hostᶜ m = colorAverage moment host m := by
  simp [colorAverage, add_comm]

theorem colorAverage_relabel (degree : Nat) (moment : SixHosts → SixMonomial degree → Real)
    (equivariant : ∀ g host m,
      moment (relabelHost g host) (relabelMonomial g m) = moment host m)
    (g : SixPermutations) (host : SixHosts) (m : SixMonomial degree) :
    colorAverage moment (relabelHost g host) (relabelMonomial g m) = colorAverage moment host m := by
  simp only [colorAverage, ← relabelHost_complement, equivariant]

def edgeAt (e : Nat) : Sym2 (Fin 6) :=
  let pair := edgeVertices[e]?.getD (0, 0)
  s(Fin.ofNat 6 pair.1, Fin.ofNat 6 pair.2)

private theorem edgeAt_ordered {u v : Fin 6} (lt : u < v) :
    edgeAt (edgeBitIndex u v) = s(u, v) := by
  simp only [edgeAt, (ordered_edge_index u v lt).2, Option.getD_some, Fin.ofNat_val_eq_self]

theorem edgeAt_distinct {u v : Fin 6} (distinct : u ≠ v) :
    edgeAt (edgeBitIndex u v) = s(u, v) := by
  rcases lt_or_gt_of_ne distinct with lt | gt
  · exact edgeAt_ordered lt
  · rw [edgeBitIndex_symm u v, edgeAt_ordered gt, Sym2.eq_swap]

theorem edges_exhaustive :
    ∀ e : Fin 15, ∃ u v : Fin 6, u < v ∧ edgeBitIndex u v = e.val := by
  decide

theorem edgeImage_distinct (t : Transport) (checked : t.check = true)
    {u v : Fin 6} (distinct : u ≠ v) :
    t.edges[edgeBitIndex u v]? =
      some (edgeBitIndex (checkedPermutation t checked u) (checkedPermutation t checked v)) := by
  rcases lt_or_gt_of_ne distinct with h | h
  · exact edgeImage t checked h
  · rw [edgeBitIndex_symm u v,
      edgeBitIndex_symm (checkedPermutation t checked u) (checkedPermutation t checked v)]
    exact edgeImage t checked h

theorem transported_edge (t : Transport) (checked : t.check = true)
    (e : Nat) (valid : e < 15) :
    edgeAt (t.edges[e]?.getD 0) = Sym2.map (checkedPermutation t checked) (edgeAt e) := by
  obtain ⟨u, v, lt, he⟩ := edges_exhaustive ⟨e, valid⟩
  change edgeBitIndex u v = e at he
  rw [← he, edgeImage t checked lt, Option.getD_some, edgeAt_ordered lt,
    edgeAt_distinct ((checkedPermutation t checked).injective.ne (ne_of_lt lt)), Sym2.map_mk]

def coordinateMoment (value : SixHosts → List (Sym2 (Fin 6)) → Real) : MomentFunction :=
  fun coordinate => value (graphOfMask coordinate.mask) (coordinate.monomial.map edgeAt)

/-- The checked raw moments inherit their required invariance from a
vertex-equivariant and color-symmetrized moment table on typed graphs. -/
theorem coordinateMoment_invariant (value : SixHosts → List (Sym2 (Fin 6)) → Real)
    (vertexInvariant : ∀ g host edges,
      value (relabelHost g host) (edges.map (Sym2.map g)) = value host edges)
    (colorInvariant : ∀ host edges, value hostᶜ edges = value host edges)
    (orderInvariant : ∀ host {first second}, first.Perm second →
      value host first = value host second) :
    Invariant (coordinateMoment value) := by
  intro t checked m wellformed
  let g := checkedPermutation t checked
  have permuted :
      ((t.relabelMonomial m).map edgeAt).Perm ((m.map edgeAt).map (Sym2.map g)) := by
    have h := (sortMonomial_perm (m.map fun e => t.edges[e]?.getD 0)).map edgeAt
    have h' : (m.map fun e => edgeAt (t.edges[e]?.getD 0)) =
        m.map (fun e => Sym2.map g (edgeAt e)) := by
      apply List.map_congr_left
      intro e he
      exact transported_edge t checked e (of_decide_eq_true (List.all_eq_true.mp wellformed e he))
    simpa only [Transport.relabelMonomial, List.map_map, Function.comp_def, h'] using h
  change value (graphOfMask t.target) ((t.relabelMonomial m).map edgeAt) =
    value (graphOfMask t.source) (m.map edgeAt)
  rw [orderInvariant _ permuted, ← transported_host t checked]
  change value (relabelHost g (optionallySwap t.swapColors (graphOfMask t.source)))
    ((m.map edgeAt).map (Sym2.map g)) = _
  rw [vertexInvariant]
  cases t.swapColors <;> simp [optionallySwap, colorInvariant]

end Jacobson.Certificate.Relabeling

import Jacobson.CertificateSamplePermutation

/-! The four vertices outside a cost edge are relabeled by the same
six-vertex permutation, inducing the corresponding four-edge permutation. -/
namespace Jacobson.Certificate.Sampling

open Relabeling Cost
open scoped Sym2

abbrev FourVertex := Fin 4
abbrev FourEdge := Fin 6

private def smallEnds (i : FourEdge) : FourVertex × FourVertex :=
  let p := fourPairs[i.val]!
  (Fin.ofNat 4 p.1,Fin.ofNat 4 p.2)

private def smallEdge (i : FourEdge) : Sym2 FourVertex := s((smallEnds i).1,(smallEnds i).2)

private theorem small_nonDiag : ∀ i : FourEdge, ¬(smallEdge i).IsDiag := by decide

def smallCatalogue (i : FourEdge) : {e : Sym2 FourVertex // ¬e.IsDiag} :=
  ⟨smallEdge i,small_nonDiag i⟩

private theorem smallCatalogue_bijective : Function.Bijective smallCatalogue := by decide

noncomputable def smallCatalogueEquiv : FourEdge ≃ {e : Sym2 FourVertex // ¬e.IsDiag} :=
  Equiv.ofBijective smallCatalogue smallCatalogue_bijective

def moveSmall (g : Equiv.Perm FourVertex) (i : FourEdge) : FourEdge :=
  let a := g (smallEnds i).1
  let b := g (smallEnds i).2
  Fin.ofNat 6 (fourPairs.idxOf (min a.val b.val,max a.val b.val))

private theorem moveSmall_value : ∀ a b : FourVertex, a ≠ b →
    let x := fourPairs.idxOf (min a.val b.val,max a.val b.val)
    x < 6 ∧ smallEdge (Fin.ofNat 6 x) = s(a,b) := by decide

private theorem moveSmall_map (g : Equiv.Perm FourVertex) (i : FourEdge) :
    smallEdge (moveSmall g i) = Sym2.map g (smallEdge i) := by
  have hn : (smallEnds i).1 ≠ (smallEnds i).2 :=
    fun h => small_nonDiag i (Sym2.mk_isDiag_iff.mpr h)
  change smallEdge (moveSmall g i) = Sym2.map g s((smallEnds i).1,(smallEnds i).2)
  rw [Sym2.map_mk]
  exact (moveSmall_value _ _ (g.injective.ne hn)).2

noncomputable def smallPerm (g : Equiv.Perm FourVertex) : Equiv.Perm FourEdge :=
  Equiv.ofBijective (moveSmall g) (by
    have undo (g : Equiv.Perm FourVertex) (i : FourEdge) :
        moveSmall g.symm (moveSmall g i) = i := by
      apply smallCatalogue_bijective.1
      apply Subtype.ext
      change smallEdge _ = smallEdge _
      rw [moveSmall_map,moveSmall_map,Sym2.map_map]
      simp
    constructor
    · exact Function.LeftInverse.injective (undo g)
    · intro i
      exact ⟨moveSmall g.symm i,by simpa using undo g.symm i⟩)

theorem smallPerm_val (g : Equiv.Perm FourVertex) (i : FourEdge) :
    (smallPerm g i).val = (moveSmall g i).val := rfl

def outsideVertex (p : EdgeSlot) (i : FourVertex) : SixVertex :=
  ((List.finRange 6).filter (fun v => decide (v ∉ edgeAt p.val)))[i.val]!

private theorem outside_mem : ∀ (p : EdgeSlot) (i : FourVertex),
    outsideVertex p i ∉ edgeAt p.val := by decide

def outsideCatalogue (p : EdgeSlot) (i : FourVertex) : {v : SixVertex // v ∉ edgeAt p.val} :=
  ⟨outsideVertex p i,outside_mem p i⟩

private theorem outside_bijective : ∀ p : EdgeSlot, Function.Bijective (outsideCatalogue p) := by decide

noncomputable def outsideEquiv (p : EdgeSlot) : FourVertex ≃ {v : SixVertex // v ∉ edgeAt p.val} :=
  Equiv.ofBijective (outsideCatalogue p) (outside_bijective p)

theorem edgePerm_map (g : SixPermutations) (e : EdgeSlot) :
    edgeAt (edgePerm g e).val = Sym2.map g (edgeAt e.val) := by
  obtain ⟨a,b,h,he,hp⟩ := position_exists e
  have onPair : ∀ i j : SixVertex, i ≠ j → edgeAt (edgeBitIndex i j) = s(i,j) := by decide
  rw [he,Sym2.map_mk]
  have perm : edgePerm g e = position (g.injective.ne h) := by rw [← hp,edgePerm_position]
  rw [perm,position_val]
  exact onPair _ _ (g.injective.ne h)

private theorem edgePerm_compl (g : SixPermutations) (e : EdgeSlot) (x : SixVertex) :
    g x ∉ edgeAt (edgePerm g e).val ↔ x ∉ edgeAt e.val := by
  rw [edgePerm_map]
  induction (edgeAt e.val) using Sym2.inductionOn with
  | _ a b =>
    rw [Sym2.map_mk]
    simp [Sym2.mem_iff,g.injective.eq_iff]

private def outsideRestrict (g : SixPermutations) (e : EdgeSlot) :
    {v : SixVertex // v ∉ edgeAt e.val} ≃ {v : SixVertex // v ∉ edgeAt (edgePerm g e).val} where
  toFun v := ⟨g v.val,(edgePerm_compl g e _).mpr v.property⟩
  invFun v := ⟨g.symm v.val,(edgePerm_compl g e _).mp (by simpa using v.property)⟩
  left_inv v := Subtype.ext (g.symm_apply_apply v.val)
  right_inv v := Subtype.ext (g.apply_symm_apply v.val)

noncomputable def outsidePerm (g : SixPermutations) (p : EdgeSlot) : Equiv.Perm FourVertex :=
  (outsideEquiv p).trans ((outsideRestrict g p).trans (outsideEquiv (edgePerm g p)).symm)

theorem outsidePerm_vertex (g : SixPermutations) (p : EdgeSlot) (i : FourVertex) :
    outsideVertex (edgePerm g p) (outsidePerm g p i) = g (outsideVertex p i) := by
  change ((outsideEquiv (edgePerm g p)) (outsidePerm g p i)).val = _
  simp only [outsidePerm,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

def outsideEdgePosition (p : EdgeSlot) (i : FourEdge) : EdgeSlot :=
  let a := outsideVertex p (smallEnds i).1
  let b := outsideVertex p (smallEnds i).2
  Fin.ofNat 15 (edgeBitIndex a b)

private theorem outside_position_map :
    ∀ (p : EdgeSlot) (i : FourEdge), edgeAt (outsideEdgePosition p i).val =
      Sym2.map (outsideVertex p) (smallEdge i) := by decide

theorem outside_positions_exact (p : EdgeSlot) :
    outsidePositions p.val = List.ofFn (fun i : FourEdge => (outsideEdgePosition p i).val) := by
  revert p
  decide

theorem outsidePerm_edge (g : SixPermutations) (p : EdgeSlot) (i : FourEdge) :
    outsideEdgePosition (edgePerm g p) (smallPerm (outsidePerm g p) i) =
      edgePerm g (outsideEdgePosition p i) := by
  apply edgeCatalogEquiv.injective
  apply Subtype.ext
  change edgeAt _ = edgeAt _
  rw [outside_position_map,edgePerm_map,outside_position_map]
  change Sym2.map (outsideVertex _) (smallEdge (moveSmall _ i)) = _
  rw [moveSmall_map,Sym2.map_map,Sym2.map_map]
  congr 1
  funext v
  exact outsidePerm_vertex g p v

end Jacobson.Certificate.Sampling

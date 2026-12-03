
import Jacobson.CertificateCostMoments
import Jacobson.CertificateModelFeasible
import Jacobson.CertificateFlagCoordinates

/-! Representation of every labelled six-vertex graph by a fifteen-bit mask,
and reindexing sums by any complete nonredundant mask catalogue. -/
namespace Jacobson.Certificate.Sampling

open Relabeling MeasureTheory Finset
open scoped BigOperators

abbrev HostClass := MulAction.orbitRel.Quotient SixPermutations SixHosts

noncomputable local instance catalogueClassType : Fintype HostClass := Fintype.ofFinite _

private def codeDraw (s : Slot) : SixVertex := Fin.ofNat 6 s.val

private theorem codeDraw_endpoints :
    ∀ i j : SixVertex, i ≠ j →
      let p := edgeBitIndex i j
      (codeDraw (firstVertex p) = i ∧ codeDraw (secondVertex p) = j) ∨
      (codeDraw (firstVertex p) = j ∧ codeDraw (secondVertex p) = i) := by decide

theorem graphOfMask_surjective : ∀ a : SixHosts, ∃ m < 32768, graphOfMask m = a := by
  classical
  intro a
  let : MeasurableSpace SixVertex := ⊤
  let : MeasurableSingletonClass SixVertex := ⟨fun _ => trivial⟩
  let K : DecoratedSampler SixVertex :=
    ⟨fun v => decide (a.Adj v.1 v.2.1),fun _ => 0,
      measurable_of_countable _,measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  refine ⟨hostMask K codeDraw,Flags.hostMask_lt K codeDraw, ?_⟩
  change sampledHost K codeDraw = a
  ext i j
  by_cases h : i=j
  · subst j
    simp
  · rw [sampledHost_adj _ _ h]
    change decide (a.Adj (codeDraw (firstVertex (position h).val))
      (codeDraw (secondVertex (position h).val))) = true ↔ _
    rw [position_val h]
    rcases codeDraw_endpoints i j h with hp | hp
    · simp [hp.1,hp.2]
    · simpa only [hp.1,hp.2,decide_eq_true_eq] using (a.adj_comm (u:=j) (v:=i))

theorem mk_relabel (p : SixPermutations) (a : SixHosts) :
    (Quotient.mk'' (relabelHost p a) : HostClass) = Quotient.mk'' a := by
  apply Quotient.sound
  exact MulAction.mem_orbit_iff.mpr ⟨p,rfl⟩

/-- A list of masks gives an enumeration of all graph isomorphism classes when
it covers every mask and distinct entries never lie in the same orbit. -/
structure CompleteHostCatalogue where
  masks : List ℕ
  nodup : masks.Nodup
  covers : ∀ n < 32768, ∃ m ∈ masks, ∃ g : SixPermutations,
    relabelHost g (graphOfMask m) = graphOfMask n
  noRepeated : ∀ {m n}, m ∈ masks → n ∈ masks → ∀ g : SixPermutations,
    relabelHost g (graphOfMask m) = graphOfMask n → m = n

namespace CompleteHostCatalogue

def toClass (C : CompleteHostCatalogue) (i : Fin C.masks.length) : HostClass :=
  Quotient.mk'' (graphOfMask C.masks[i])

private theorem bijective (C : CompleteHostCatalogue) : Function.Bijective C.toClass := by
  constructor
  · intro i j hij
    change (Quotient.mk'' (graphOfMask C.masks[i]) : HostClass) =
      Quotient.mk'' (graphOfMask C.masks[j]) at hij
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact hij)
    exact Fin.ext (C.nodup.getElem_inj_iff.mp
      (C.noRepeated (List.getElem_mem j.isLt) (List.getElem_mem i.isLt) g hg).symm)
  · intro a
    refine Quotient.inductionOn' a (fun a => ?_)
    obtain ⟨n,hn,rfl⟩ := graphOfMask_surjective a
    obtain ⟨m,hm,g,hg⟩ := C.covers n hn
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hm
    refine ⟨⟨i,hi⟩,?_⟩
    change (Quotient.mk'' (graphOfMask C.masks[i]) : HostClass) = Quotient.mk'' (graphOfMask n)
    rw [he,← hg,mk_relabel]

noncomputable def toClassEquiv (C : CompleteHostCatalogue) :
    Fin C.masks.length ≃ HostClass := Equiv.ofBijective C.toClass C.bijective

noncomputable def representativeMask (C : CompleteHostCatalogue) (a : HostClass) : ℕ :=
  C.masks[C.toClassEquiv.symm a]

theorem rep_valid (C : CompleteHostCatalogue) :
    Function.LeftInverse Quotient.mk'' (fun a => graphOfMask (C.representativeMask a)) :=
  fun a => C.toClassEquiv.apply_symm_apply a

theorem rep_of_index (C : CompleteHostCatalogue) (i : Fin C.masks.length) :
    C.representativeMask (C.toClassEquiv i) = C.masks[i] := by
  unfold representativeMask
  simp

theorem sum_representatives (C : CompleteHostCatalogue) (f : ℕ → ℝ) :
    (C.masks.map f).sum = ∑ a : HostClass, f (C.representativeMask a) := by
  rw [← C.toClassEquiv.sum_comp]
  simp_rw [C.rep_of_index]
  calc
    _ = (List.ofFn (fun i : Fin C.masks.length => f C.masks[i])).sum := by
      change _ = (List.ofFn (f ∘ fun i : Fin C.masks.length => C.masks[i])).sum
      rw [← List.map_ofFn]
      exact congrArg (fun l : List ℕ => (l.map f).sum)
        (List.ofFn_getElem (xs := C.masks)).symm
    _ = _ := List.sum_ofFn

end CompleteHostCatalogue

variable {Ω : Type*} [MeasurableSpace Ω]

theorem evaluate_classMoment_eq_of_eval {K : DecoratedSampler Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (mask : ℕ)
    (p q : SparsePolynomial) (h : ∀ w, polynomialValue w p = polynomialValue w q) :
    Local.evaluateHostPolynomial (coordinateMoment (classMoment K μ)) mask p =
      Local.evaluateHostPolynomial (coordinateMoment (classMoment K μ)) mask q := by
  simp_rw [evaluate_classMoment,h]

end Jacobson.Certificate.Sampling


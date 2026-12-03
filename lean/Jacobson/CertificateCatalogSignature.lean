import Jacobson.CertificateTransportSemantics
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort

namespace Jacobson.Certificate.UniversalLower.Catalog

open Relabeling
open scoped BigOperators

private def sumSix (f : Fin 6 → Nat) : Nat := ((List.finRange 6).map f).sum

private theorem sumSix_eq (f : Fin 6 → Nat) : sumSix f = ∑ i, f i := by
  have h : (List.finRange 6).toFinset = (Finset.univ : Finset (Fin 6)) := by
    ext i
    simp only [List.mem_toFinset, List.mem_finRange, Finset.mem_univ]
  rw [sumSix, Finset.sum_list_map_count, h]
  apply Finset.sum_congr rfl
  intro i _
  rw [List.count_eq_one_of_mem (List.nodup_finRange 6) (List.mem_finRange i), one_nsmul]

def vertexDegree (a : SixHosts) [DecidableRel a.Adj] (u : Fin 6) : Nat :=
  sumSix fun v => if a.Adj u v then 1 else 0

def vertexSignature (a : SixHosts) [DecidableRel a.Adj] (u : Fin 6) : Nat :=
  let triangles := sumSix fun v => sumSix fun w =>
    if a.Adj u v ∧ a.Adj u w ∧ a.Adj v w then 1 else 0
  let neighbours := sumSix fun v => if a.Adj u v then 7 ^ vertexDegree a v else 0
  vertexDegree a u + 7 * (triangles + 31 * neighbours)

def signature (a : SixHosts) [DecidableRel a.Adj] : Nat :=
  sumSix fun u => vertexSignature a u ^ 2

def maskSignature (mask : Nat) : Nat :=
  letI : DecidableRel (graphOfMask mask).Adj := fun u v =>
    inferInstanceAs (Decidable (u ≠ v ∧ mask.testBit (edgeBitIndex u v) = true))
  signature (graphOfMask mask)

private theorem vertexDegree_relabel (p : SixPermutations) (a : SixHosts)
    [DecidableRel a.Adj] [DecidableRel (relabelHost p a).Adj] (u : Fin 6) :
    vertexDegree (relabelHost p a) (p u) = vertexDegree a u := by
  simp only [vertexDegree, sumSix_eq]
  rw [← Equiv.sum_comp p]
  apply Finset.sum_congr rfl
  intro v _
  simp only [relabelHost, SimpleGraph.comap_adj, Equiv.symm_apply_apply]

private theorem vertexSignature_relabel (p : SixPermutations) (a : SixHosts)
    [DecidableRel a.Adj] [DecidableRel (relabelHost p a).Adj] (u : Fin 6) :
    vertexSignature (relabelHost p a) (p u) = vertexSignature a u := by
  simp only [vertexSignature, sumSix_eq]
  rw [vertexDegree_relabel]
  have h₁ :
      (∑ v : Fin 6, ∑ w : Fin 6,
        if (relabelHost p a).Adj (p u) v ∧ (relabelHost p a).Adj (p u) w ∧
          (relabelHost p a).Adj v w then 1 else 0) =
      (∑ v : Fin 6, ∑ w : Fin 6, if a.Adj u v ∧ a.Adj u w ∧ a.Adj v w then 1 else 0) := by
    rw [← Equiv.sum_comp p]
    apply Finset.sum_congr rfl
    intro v _
    rw [← Equiv.sum_comp p]
    apply Finset.sum_congr rfl
    intro w _
    simp only [relabelHost, SimpleGraph.comap_adj, Equiv.symm_apply_apply]
  have h₂ :
      (∑ v : Fin 6, if (relabelHost p a).Adj (p u) v then
        7 ^ vertexDegree (relabelHost p a) v else 0) =
      (∑ v : Fin 6, if a.Adj u v then 7 ^ vertexDegree a v else 0) := by
    rw [← Equiv.sum_comp p]
    apply Finset.sum_congr rfl
    intro v _
    rw [vertexDegree_relabel]
    simp only [relabelHost, SimpleGraph.comap_adj, Equiv.symm_apply_apply]
  rw [h₁, h₂]

theorem signature_relabel (p : SixPermutations) (a : SixHosts)
    [DecidableRel a.Adj] [DecidableRel (relabelHost p a).Adj] :
    signature (relabelHost p a) = signature a := by
  simp only [signature, sumSix_eq]
  rw [← Equiv.sum_comp p]
  apply Finset.sum_congr rfl
  intro u _
  rw [vertexSignature_relabel]

private theorem signature_congr (a b : SixHosts) (h : a = b)
    [d : DecidableRel a.Adj] [e : DecidableRel b.Adj] :
    signature a = signature b := by
  subst b
  have he : e = d := Subsingleton.elim _ _
  subst e
  rfl

theorem maskSignature_invariant (p : SixPermutations) (m n : Nat)
    (h : relabelHost p (graphOfMask m) = graphOfMask n) :
    maskSignature m = maskSignature n := by
  let dm : DecidableRel (graphOfMask m).Adj := fun u v =>
    inferInstanceAs (Decidable (u ≠ v ∧ m.testBit (edgeBitIndex u v) = true))
  let dn : DecidableRel (graphOfMask n).Adj := fun u v =>
    inferInstanceAs (Decidable (u ≠ v ∧ n.testBit (edgeBitIndex u v) = true))
  let dr : DecidableRel (relabelHost p (graphOfMask m)).Adj := h.symm ▸ dn
  calc
    maskSignature m = @signature (relabelHost p (graphOfMask m)) dr :=
      (@signature_relabel p (graphOfMask m) dm dr).symm
    _ = maskSignature n := @signature_congr _ _ h dr dn

end Jacobson.Certificate.UniversalLower.Catalog

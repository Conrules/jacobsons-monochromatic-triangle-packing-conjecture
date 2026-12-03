
import Jacobson.CertificateRootedNumerics
import Jacobson.CertificateRootedChunkCheck

/-! Connect the numerical checker to the rooted flag formula for arbitrary
edge weights. The integer data used by the checker are an input. -/
namespace Jacobson.Certificate.Flags

open Orbits Local RootNumerics

def Scheme.numerics (s : Scheme) : RootNumerics.Scheme where
  root := s.size.rootEdges
  left := s.size.attachmentEdges false
  right := s.size.attachmentEdges true
  markLeft := s.markerEdges false
  markRight := s.markerEdges true
  indices := s.indices

def Family.numerics (f : Family) : RootNumerics.Family where
  scheme := f.scheme.numerics
  rootMask := f.rootMask
  dim := f.dimension
  factor := f.factor.poly f.scheme.size

private theorem insertEdge_eq (e : Nat) (m : Monomial) :
    RootNumerics.insertEdge e m = insertVariable e m := by
  induction m with
  | nil => rfl
  | cons head tail ih =>
    simp only [RootNumerics.insertEdge,insertVariable,ih]

theorem sortEdges_eq (m : Monomial) : RootNumerics.sortEdges m = sortMonomial m := by
  simp only [RootNumerics.sortEdges,sortMonomial,show RootNumerics.insertEdge = insertVariable from
    funext fun e => funext fun a => insertEdge_eq e a]

private theorem extract_eq (m : Nat) (edges : List Nat) :
    RootNumerics.extract m edges = Cost.extractMask m edges := rfl

private theorem forget_checked_feature (i d : Nat) (v : Monomial) :
    (if i < d then some (i,v) else none) =
      Option.map (fun z : Feature d => (z.1.val,z.2))
        (if h : i < d then some (⟨i,h⟩,v) else none) := by
  by_cases h : i < d <;> simp [h]

theorem Scheme.numerics_features (s : Scheme) (d m : Nat) (right : Bool) :
    s.numerics.features d m right =
      (s.flagFeatures d m right).map (fun (i,es) => (i.val,es)) := by
  cases right <;>
    simp only [RootNumerics.Scheme.features,RootNumerics.Scheme.featuresAt,
      Scheme.numerics,Scheme.flagFeatures,extract_eq,Bool.false_eq_true,if_true,if_false,
      List.map_filterMap]
  all_goals
    apply List.filterMap_congr
    intro a _
    obtain ⟨v,k⟩ := a
    exact forget_checked_feature _ _ _

theorem FamilyLookup.numerics_oriented (f : FamilyLookup) (entry : Nat → Nat → Int) (mask : Nat)
    (hentry : ∀ i j : Fin f.family.dimension, entry i.val j.val = f.entry i j) :
    f.family.numerics.oriented entry mask = f.polynomial mask := by
  have oriented : f.family.numerics.oriented entry mask =
      (if f.family.applies mask then
        f.family.numerics.factor.flatMap (fun (m,a) =>
          (f.family.numerics.scheme.features f.family.dimension mask true).flatMap (fun (j,r) =>
            (f.family.numerics.scheme.features f.family.dimension mask false).map (fun (i,l) =>
              (RootNumerics.sortEdges (m ++ RootNumerics.sortEdges (l ++ r)), (-1)*(a*entry i j)))))
        else []) := rfl
  rw [oriented]
  unfold FamilyLookup.polynomial Family.polynomialBy
  by_cases ha : f.family.applies mask
  · simp only [if_pos ha,Family.numerics,Scheme.numerics_features,
      List.flatMap_map,List.map_map,Function.comp_def,sortEdges_eq,
      scalePolynomial,mulPolynomial,mulTerm,pairTermsBy,List.map_flatMap,hentry]
  · simp only [if_neg ha]

theorem numerics_oriented_eq (lookups : List FamilyLookup) (data : List RootNumerics.Family)
    (entry : RootNumerics.Entry)
    (hdata : data = lookups.map (fun f => f.family.numerics))
    (hentry : ∀ g f, lookups[g]? = some f →
      ∀ i j : Fin f.family.dimension, entry g i.val j.val = f.entry i j)
    (mask : Nat) :
    RootNumerics.oriented data entry mask = cachedRootedPolynomial lookups mask := by
  rw [RootNumerics.oriented,hdata,← List.map_zipIdx,List.flatMap_map]
  have he : cachedRootedPolynomial lookups mask =
      lookups.zipIdx.flatMap (fun f => f.1.polynomial mask) := by
    have h := List.flatMap_map (Prod.fst : FamilyLookup × Nat → FamilyLookup)
      (fun f => f.polynomial mask) lookups.zipIdx
    rw [List.zipIdx_map_fst] at h
    exact h
  rw [he]
  apply List.flatMap_congr
  intro f hf
  obtain ⟨f,g⟩ := f
  exact f.numerics_oriented (entry g) mask
    (hentry g f (List.mem_zipIdx_iff_getElem?.mp hf))

theorem numerics_atPose_eq (lookups : List FamilyLookup) (data : List RootNumerics.Family)
    (entry : RootNumerics.Entry)
    (hdata : data = lookups.map (fun f => f.family.numerics))
    (hentry : ∀ g f, lookups[g]? = some f →
      ∀ i j : Fin f.family.dimension, entry g i.val j.val = f.entry i j)
    (mask : Nat) (edges : Array Nat) :
    RootNumerics.atPose data entry mask edges = rootedWithEdges lookups mask edges := by
  rw [RootNumerics.atPose,numerics_oriented_eq lookups data entry hdata hentry]
  unfold rootedWithEdges RootNumerics.relabel relabelPolynomial Transport.relabelMonomial
  simp only [sortEdges_eq]
  rfl

end Jacobson.Certificate.Flags

namespace Jacobson.Certificate.RootNumerics

private theorem mergeAdjacent_value (weight : Nat → Real) (p : Polynomial) :
    polynomialValue weight (mergeAdjacent p) = polynomialValue weight p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨m,c⟩ := hd
    rw [mergeAdjacent]
    cases hs : mergeAdjacent tl with
    | nil =>
      rw [hs] at ih
      simp only [polynomialValue_cons,polynomialValue_nil] at ih ⊢
      rw [← ih]
    | cons head tail =>
      obtain ⟨n,d⟩ := head
      rw [hs] at ih
      by_cases he : m = n
      · subst n
        simp only [beq_self_eq_true, ↓reduceIte, polynomialValue_cons, Int.cast_add] at ⊢ ih
        rw [← ih]
        ring
      · have hb : (m == n) = false := beq_eq_false_iff_ne.mpr he
        simp only [hb, Bool.false_eq_true, ↓reduceIte, polynomialValue_cons] at ⊢ ih
        rw [← ih]

private theorem splitKey_filters (k : Nat) (xs : List KeyedTerm) :
    splitKey k xs = (xs.filter (fun a => !a.1.testBit k),xs.filter (fun a => a.1.testBit k)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : x.1.testBit k <;> simp [splitKey,ih,h]

private theorem sortKeys_perm (b : Nat) (xs : List KeyedTerm) : (sortKeys b xs).Perm xs := by
  induction b generalizing xs with
  | zero => rfl
  | succ b ih =>
    rw [sortKeys,splitKey_filters]
    apply ((ih _).append (ih _)).trans
    simpa only [Bool.not_not] using List.filter_append_perm (fun a : KeyedTerm => !a.1.testBit b) xs

theorem normalize_value (weight : Nat → Real) (p : Polynomial) :
    polynomialValue weight (normalize p) = polynomialValue weight p := by
  rw [normalize,polynomialValue_removeZeros,mergeAdjacent_value]
  have hp := (sortKeys_perm 12 (p.map fun t => (key t.1,t))).map Prod.snd
  have he : (p.map (fun t => (key t.1,t))).map Prod.snd = p := by
    simp [List.map_map,Function.comp_def]
  rw [he] at hp
  exact (hp.map _).sum_eq

theorem chunk_value (data : List Family) (entry : Entry) (mask : Nat)
    (edges : List (Array Nat)) (weight : Nat → Real) :
    polynomialValue weight (chunk data entry mask edges) =
      (edges.map fun pose => polynomialValue weight (atPose data entry mask pose)).sum := by
  unfold chunk
  rw [normalize_value]
  induction edges with
  | nil => rfl
  | cons e L ih =>
    rw [List.flatMap_cons,polynomialValue_append,normalize_value,ih,List.map_cons,List.sum_cons]

theorem normalizedEquality_sound (weight : Nat → Real) {p q : Polynomial}
    (h : normalize p == normalize q) :
    polynomialValue weight p = polynomialValue weight q := by
  simpa only [normalize_value] using congrArg (polynomialValue weight) (beq_iff_eq.mp h)

end Jacobson.Certificate.RootNumerics

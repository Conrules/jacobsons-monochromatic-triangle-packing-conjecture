import Jacobson.EffectiveSupportGeometry
import Mathlib.Data.Finset.Max

open scoped BigOperators

namespace Jacobson.EffectiveSupport

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The root itself is included in the missing-neighbor count. -/
def missingNeighbors (adj : V → V → Bool) (r : V) : Finset V :=
  Finset.univ.filter (fun v => adj r v = false)

/-- Roots selected in order, with a vertex assigned to its first missed
root. The degree comparison uses the whole graph at every step. -/
structure GreedyPartition (adj : V → V → Bool) (C : Finset V) where
  size : ℕ
  root : Fin size → V
  cls : {v // v ∈ C} → Fin size
  root_mem : ∀ i, root i ∈ C
  root_adj : ∀ {i j}, i ≠ j → adj (root i) (root j) = true
  prior_adj : ∀ (v : {v // v ∈ C}) (i : Fin size),
    i < cls v → adj (root i) v = true
  missing : ∀ v, adj (root (cls v)) v = false
  min_missing : ∀ v, (missingNeighbors adj (root (cls v))).card ≤
    (missingNeighbors adj v).card

variable (adj : V → V → Bool)

theorem nonemptyGreedyPartition
    (hdiag : ∀ v, adj v v = false) (hsym : ∀ u v, adj u v = adj v u)
    (C : Finset V) : Nonempty (GreedyPartition adj C) := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases hempty : C = ∅
    · subst C
      have hv (v : {v // v ∈ (∅ : Finset V)}) : False := Finset.notMem_empty v.val v.property
      exact ⟨⟨0, Fin.elim0, fun v => (hv v).elim, fun i => i.elim0,
        fun {i} => Fin.elim0 i, fun v => (hv v).elim, fun v => (hv v).elim,
        fun v => (hv v).elim⟩⟩
    obtain ⟨r, hr, hmin⟩ := C.exists_min_image
      (fun v => (missingNeighbors adj v).card) (Finset.nonempty_iff_ne_empty.mpr hempty)
    let tail := C.filter (fun v => adj r v = true)
    have htail : tail ⊂ C := Finset.filter_ssubset.mpr ⟨r, hr, by simp [hdiag]⟩
    obtain ⟨P⟩ := ih tail htail
    let root : Fin (P.size + 1) → V := Fin.cases r P.root
    let cls (v : {v // v ∈ C}) : Fin (P.size + 1) :=
      if h : adj r v = true then (P.cls ⟨v, Finset.mem_filter.mpr ⟨v.property, h⟩⟩).succ
      else 0
    refine ⟨⟨P.size+1, root, cls, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hr
      · exact Finset.mem_of_mem_filter _ (P.root_mem j)
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun h => (h rfl).elim) (fun j' _ => ?_) j
        exact (Finset.mem_filter.mp (P.root_mem j')).2
      · refine Fin.cases (fun _ => ?_) (fun j' hne => ?_) j
        · change adj (P.root i') r = true
          rw [hsym]
          exact (Finset.mem_filter.mp (P.root_mem i')).2
        · exact P.root_adj (fun h => hne (congrArg Fin.succ h))
    · intro v i hi
      classical
      by_cases h : adj r v = true
      · let v' : {v // v ∈ tail} := ⟨v, Finset.mem_filter.mpr ⟨v.property, h⟩⟩
        have hcls : cls v = (P.cls v').succ := dif_pos h
        rw [hcls] at hi
        revert hi
        refine Fin.cases (fun _ => h) (fun j hj => ?_) i
        exact P.prior_adj v' j (Fin.succ_lt_succ_iff.mp hj)
      · have hcls : cls v = 0 := dif_neg h
        rw [hcls] at hi
        exact (Fin.not_lt_zero i hi).elim
    · intro v
      by_cases h : adj r v = true
      · simp only [cls, dif_pos h, root, Fin.cases_succ]
        exact P.missing _
      · simpa only [cls, dif_neg h, root, Fin.cases_zero] using Bool.eq_false_of_not_eq_true h
    · intro v
      by_cases h : adj r v = true
      · simp only [cls, dif_pos h, root, Fin.cases_succ]
        exact P.min_missing _
      · simp only [cls, dif_neg h, root, Fin.cases_zero]
        exact hmin v v.property

namespace GreedyPartition

variable {adj}

omit [DecidableEq V] in
theorem root_injective {C : Finset V} (P : GreedyPartition adj C)
    (hdiag : ∀ v, adj v v = false) : Function.Injective P.root := by
  intro i j h
  by_contra hne
  have had := P.root_adj hne
  rw [h, hdiag] at had
  contradiction

end GreedyPartition

#print axioms nonemptyGreedyPartition
#print axioms GreedyPartition.root_injective

end Jacobson.EffectiveSupport

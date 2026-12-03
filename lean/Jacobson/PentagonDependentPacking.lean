import Jacobson.PentagonPackingTransport
import Mathlib.Tactic

/-! Deleting wrong-colour candidates and restoring every internal edge's
mass. All assertions are finite and preserve the original index set. -/
namespace Jacobson.Pentagon.Dependent

open scoped BigOperators

noncomputable section

variable {E : Type*} [Fintype E] {A : E → Type*} [∀ e, Fintype (A e)]

def survivingMass (weight : (e : E) → A e → ℝ) (valid : (e : E) → A e → Prop)
    [∀ e a, Decidable (valid e a)] (e : E) : ℝ :=
  ∑ a, if valid e a then weight e a else 0

def deletedMass (weight : (e : E) → A e → ℝ) (valid : (e : E) → A e → Prop)
    [∀ e a, Decidable (valid e a)] (e : E) : ℝ :=
  ∑ a, if valid e a then 0 else weight e a

def normalizedSurvivor (weight : (e : E) → A e → ℝ) (valid : (e : E) → A e → Prop)
    [∀ e a, Decidable (valid e a)] (e : E) (a : A e) : ℝ :=
  if valid e a then weight e a / survivingMass weight valid e else 0

theorem surviving_add_deleted
    (weight : (e : E) → A e → ℝ) (valid : (e : E) → A e → Prop)
    [∀ e a, Decidable (valid e a)] (e : E) :
    survivingMass weight valid e+deletedMass weight valid e = ∑ a, weight e a := by
  unfold survivingMass deletedMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp

theorem surviving_mass_lower
    (weight : (e : E) → A e → ℝ) (valid : (e : E) → A e → Prop)
    [∀ e a, Decidable (valid e a)]
    (loss : ℝ) (hnormalized : ∀ e, ∑ a, weight e a = 1)
    (hdeleted : ∀ e, deletedMass weight valid e ≤ loss) (e : E) :
    1-loss ≤ survivingMass weight valid e := by
  have hid := surviving_add_deleted weight valid e
  rw [hnormalized e] at hid
  linarith [hdeleted e]

theorem normalized_survivor_total
    (weight : (e : E) → A e → ℝ) (valid : (e : E) → A e → Prop)
    [∀ e a, Decidable (valid e a)]
    (e : E) (hpositive : 0 < survivingMass weight valid e) :
    ∑ a, normalizedSurvivor weight valid e a = 1 := by
  have heq : (∑ a, normalizedSurvivor weight valid e a) =
      survivingMass weight valid e / survivingMass weight valid e := by
    change (∑ a, if valid e a then weight e a/survivingMass weight valid e else 0) =
      (∑ a, if valid e a then weight e a else 0)/survivingMass weight valid e
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : valid e a <;> simp only [ha,ite_true,ite_false,zero_div]
  rw [heq]
  exact div_self (ne_of_gt hpositive)

theorem normalized_survivor_bound
    (weight : (e : E) → A e → ℝ) (valid : (e : E) → A e → Prop)
    [∀ e a, Decidable (valid e a)]
    (loss : ℝ) (hloss : loss < 1)
    (hweight : ∀ e a, 0 ≤ weight e a)
    (hsurvive : ∀ e, 1-loss ≤ survivingMass weight valid e)
    (e : E) (a : A e) :
    0 ≤ normalizedSurvivor weight valid e a ∧
      normalizedSurvivor weight valid e a ≤ weight e a/(1-loss) := by
  have hden : 0 < survivingMass weight valid e := by linarith [hsurvive e]
  unfold normalizedSurvivor
  split_ifs
  · constructor
    · exact div_nonneg (hweight e a) hden.le
    · exact div_le_div_of_nonneg_left (hweight e a) (by linarith) (hsurvive e)
  · exact ⟨le_rfl, div_nonneg (hweight e a) (by linarith)⟩

/-- Each cross edge may be incident to a different subset of candidate
triangles. Its post-normalization load is bounded by the common reserve. -/
theorem normalized_survivor_load
    (weight : (e : E) → A e → ℝ) (valid : (e : E) → A e → Prop)
    [∀ e a, Decidable (valid e a)]
    (incident : (e : E) → A e → Prop) [∀ e a, Decidable (incident e a)]
    (loss β : ℝ) (hloss : loss < 1)
    (hweight : ∀ e a, 0 ≤ weight e a)
    (hsurvive : ∀ e, 1-loss ≤ survivingMass weight valid e)
    (hload : (∑ e, ∑ a, if incident e a then weight e a else 0) ≤ β) :
    (∑ e, ∑ a, if incident e a then normalizedSurvivor weight valid e a else 0) ≤
      β/(1-loss) := by
  calc
    (∑ e, ∑ a, if incident e a then normalizedSurvivor weight valid e a else 0) ≤
        ∑ e, ∑ a, if incident e a then weight e a/(1-loss) else 0 := by
      apply Finset.sum_le_sum
      intro e _
      apply Finset.sum_le_sum
      intro a _
      split_ifs
      · exact (normalized_survivor_bound weight valid loss hloss hweight hsurvive e a).2
      · rfl
    _ = (∑ e, ∑ a, if incident e a then weight e a else 0)/(1-loss) := by
      simp_rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> simp
    _ ≤ β/(1-loss) := div_le_div_of_nonneg_right hload (by linarith)


variable {V : Type*} [Fintype V] [DecidableEq V]

theorem internal_origin_load
    (triangle : (e : E) → A e → Triangle V) (origin : E → Edge V)
    (mass : (e : E) → A e → ℝ)
    (hinjective : Function.Injective origin)
    (hnormalized : ∀ e, ∑ a, mass e a = 1)
    (f : Edge V)
    (hincident : ∀ e a, Incident f (triangle e a) ↔ origin e = f) :
    (∑ e, ∑ a, if Incident f (triangle e a) then mass e a else 0) ≤ 1 := by
  classical
  have heq :
      (∑ e, ∑ a, if Incident f (triangle e a) then mass e a else 0) =
      (((Finset.univ.filter (fun e => origin e = f)).card : ℕ) : ℝ) := by
    calc
      _ = ∑ e : E, if origin e = f then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        simp_rw [hincident]
        split_ifs <;> simp_all
      _ = _ := by simp
  have hcard : (Finset.univ.filter (fun e => origin e = f)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro e he e' he'
    exact hinjective ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp he').2.symm)
  rw [heq]
  exact_mod_cast hcard

/-- All internal origin edges are packed with total weight one. Correct
cross-edge capacities survive deletion and normalization. -/
theorem packing_from_auxiliary_candidates
    (χ : Coloring V) (color : Color)
    (triangle : (e : E) → A e → Triangle V) (origin : E → Edge V)
    (internal : Edge V → Prop) (valid : (e : E) → A e → Prop)
    [∀ e a, Decidable (valid e a)]
    (weight : (e : E) → A e → ℝ) (loss β : ℝ)
    (hloss : loss < 1)
    (hinjective : Function.Injective origin)
    (hweight : ∀ e a, 0 ≤ weight e a)
    (hnormalized : ∀ e, ∑ a, weight e a = 1)
    (hdeleted : ∀ e, deletedMass weight valid e ≤ loss)
    (hmono : ∀ e a, valid e a → Monochromatic χ color (triangle e a))
    (hgeometry : ∀ f, internal f → ∀ e a,
      Incident f (triangle e a) ↔ origin e = f)
    (hcross : ∀ f, ¬ internal f →
      (∑ e, ∑ a, if Incident f (triangle e a) then weight e a else 0) ≤ β)
    (hreserve : β/(1-loss) ≤ 1) :
    ∃ x : Triangle V → ℝ,
      IsFractionalPacking χ color x ∧ packingMass x = (Fintype.card E : ℝ) := by
  classical
  let mass : (e : E) → A e → ℝ := normalizedSurvivor weight valid
  have hsurvive : ∀ e, 1-loss ≤ survivingMass weight valid e :=
    surviving_mass_lower weight valid loss hnormalized hdeleted
  have hpositive : ∀ e, 0 < survivingMass weight valid e := by
    intro e
    linarith [hsurvive e]
  have hm0 : ∀ e a, 0 ≤ mass e a := by
    intro e a
    exact (normalized_survivor_bound weight valid loss hloss hweight hsurvive e a).1
  have hm1 : ∀ e, ∑ a, mass e a = 1 :=
    fun e => normalized_survivor_total weight valid e (hpositive e)
  have hmmono : ∀ e a, 0 < mass e a → Monochromatic χ color (triangle e a) := by
    intro e a hp
    apply hmono e a
    by_contra hn
    have hz : mass e a = 0 := by simp [mass, normalizedSurvivor, hn]
    linarith
  have hmcap : ∀ f : Edge V,
      (∑ e, ∑ a, if Incident f (triangle e a) then mass e a else 0) ≤ 1 := by
    intro f
    by_cases hf : internal f
    · exact internal_origin_load triangle origin mass hinjective hm1 f (hgeometry f hf)
    · exact (normalized_survivor_load weight valid (fun e a => Incident f (triangle e a))
        loss β hloss hweight hsurvive (hcross f hf)).trans hreserve
  let indexTriangle : (Σ e, A e) → Triangle V := fun i => triangle i.1 i.2
  let indexMass : (Σ e, A e) → ℝ := fun i => mass i.1 i.2
  refine ⟨transportedWeights indexTriangle indexMass, ?_, ?_⟩
  · apply transported_fractional_packing χ color indexTriangle indexMass
    · intro i
      exact hm0 i.1 i.2
    · intro i hi
      exact hmmono i.1 i.2 hi
    · intro f
      simpa only [indexTriangle,indexMass,Fintype.sum_sigma] using hmcap f
  · rw [transported_mass]
    simp only [indexMass,Fintype.sum_sigma]
    simp_rw [hm1]
    simp


end
end Jacobson.Pentagon.Dependent


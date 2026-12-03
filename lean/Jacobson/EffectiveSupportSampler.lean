import Jacobson.EffectiveSupportFinite
import Jacobson.EffectiveSupportSeed

namespace Jacobson.EffectiveSupport.Sampling

open MeasureTheory

abbrev SeedIndex (V : Type*) := V ⊕ (V × V)

def edgeIndex {V : Type*} [LinearOrder V] (i j : V) : SeedIndex V :=
  Sum.inr (min i j, max i j)

theorem edgeIndex_symm {V : Type*} [LinearOrder V] (i j : V) :
    edgeIndex i j = edgeIndex j i := by simp [edgeIndex, min_comm, max_comm]

private theorem edgeIndex_eq {V : Type*} [LinearOrder V] {i j k l : V}
    (h : edgeIndex i j = edgeIndex k l) : (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  rcases le_total i j with h₁ | h₁ <;> rcases le_total k l with h₂ | h₂
  · left
    simpa [edgeIndex, min_eq_left h₁, max_eq_right h₁, min_eq_left h₂, max_eq_right h₂] using h
  · right
    simpa [edgeIndex, min_eq_left h₁, max_eq_right h₁, min_eq_right h₂, max_eq_left h₂] using h
  · right
    have h' : j = k ∧ i = l := by
      simpa [edgeIndex, min_eq_right h₁, max_eq_left h₁, min_eq_left h₂, max_eq_right h₂] using h
    exact ⟨h'.2,h'.1⟩
  · left
    have h' : j = l ∧ i = k := by
      simpa [edgeIndex, min_eq_right h₁, max_eq_left h₁, min_eq_right h₂, max_eq_left h₂] using h
    exact ⟨h'.2,h'.1⟩

def edgeSlots {V : Type*} [LinearOrder V] (i j : V) : Fin 3 → SeedIndex V :=
  ![Sum.inl i, Sum.inl j, edgeIndex i j]

theorem edgeSlots_injective {V : Type*} [LinearOrder V] {i j : V} (hij : i ≠ j) :
    Function.Injective (edgeSlots i j) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [edgeSlots, edgeIndex]

theorem edgeSlots_disjoint {V : Type*} [LinearOrder V] {i j k l : V}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (a b : Fin 3) :
    edgeSlots i j a ≠ edgeSlots k l b := by
  fin_cases a <;> fin_cases b <;> simp [edgeSlots, edgeIndex, hik, hil, hjk, hjl]
  intro hmin hmax
  have h : edgeIndex i j = edgeIndex k l := by simp [edgeIndex, hmin, hmax]
  exact (edgeIndex_eq h).elim (fun h => hik h.1) (fun h => hil h.1)

def triangleSlots {V : Type*} [LinearOrder V] (i j k : V) : Fin 6 → SeedIndex V :=
  ![Sum.inl i, Sum.inl j, Sum.inl k, edgeIndex i j, edgeIndex i k, edgeIndex j k]

theorem triangleSlots_injective {V : Type*} [LinearOrder V] {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Function.Injective (triangleSlots i j k) := by
  have h₁ : edgeIndex i j ≠ edgeIndex i k := fun h =>
    (edgeIndex_eq h).elim (fun h => hjk h.2) (fun h => hik h.1)
  have h₂ : edgeIndex i j ≠ edgeIndex j k := fun h =>
    (edgeIndex_eq h).elim (fun h => hij h.1) (fun h => hik h.1)
  have h₃ : edgeIndex i k ≠ edgeIndex j k := fun h =>
    (edgeIndex_eq h).elim (fun h => hij h.1) (fun h => hik h.1)
  intro a b he
  fin_cases a <;> fin_cases b
  all_goals first
    | rfl
    | solve | simp [triangleSlots, edgeIndex, hij, hik, hjk, Ne.symm hij, Ne.symm hik, Ne.symm hjk] at he
    | exact (h₁ he).elim
    | exact (h₁ he.symm).elim
    | exact (h₂ he).elim
    | exact (h₂ he.symm).elim
    | exact (h₃ he).elim
    | exact (h₃ he.symm).elim

variable {Ω : Type*} [MeasurableSpace Ω]

def tripleSeed (x : Fin 3 → Ω) : Ω × Ω × Ω := (x 0,x 1,x 2)

theorem measurable_tripleSeed : Measurable (tripleSeed : (Fin 3 → Ω) → Ω × Ω × Ω) :=
  (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk (measurable_pi_apply _))

def edgeSeed {V : Type*} [LinearOrder V] (i j : V) (x : SeedIndex V → Ω) : Ω × Ω × Ω :=
  tripleSeed (fun a => x (edgeSlots i j a))

def swapSeed (x : Ω × Ω × Ω) : Ω × Ω × Ω := (x.2.1,x.1,x.2.2)

omit [MeasurableSpace Ω] in
theorem edgeSeed_symm {V : Type*} [LinearOrder V] (i j : V) (x : SeedIndex V → Ω) :
    edgeSeed j i x = swapSeed (edgeSeed i j x) := by
  simp [edgeSeed, edgeSlots, tripleSeed, swapSeed, edgeIndex_symm j i]

/-- Feasibility in the independent seed representation. The same three
vertex seeds are shared by the three pair observations. -/
structure FeasibleDecoratedModel (μ : Measure Ω) (q : ℝ)
    (color : Ω × Ω × Ω → Bool) (weight : Ω × Ω × Ω → ℝ) : Prop where
  color_measurable : Measurable color
  weight_measurable : Measurable weight
  weight_bound : ∀ a, 0 ≤ weight a ∧ weight a ≤ 1
  symmetric : ∀ᵐ x ∂seedLaw μ (Fin 3),
    color (tripleSeed x) = color (swapSeed (tripleSeed x)) ∧
      weight (tripleSeed x) = weight (swapSeed (tripleSeed x))
  cap : ∀ᵐ x ∂seedLaw μ (Fin 3),
    color (tripleSeed x) = true → weight (tripleSeed x) ≤ q
  triangle : ∀ᵐ x ∂seedLaw μ (Fin 6),
    let a : Ω × Ω × Ω := (x 0,x 1,x 3)
    let b : Ω × Ω × Ω := (x 0,x 2,x 4)
    let c : Ω × Ω × Ω := (x 1,x 2,x 5)
    color a = color b → color a = color c → 1 ≤ weight a+weight b+weight c

namespace FeasibleDecoratedModel

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ}
variable {color : Ω × Ω × Ω → Bool} {weight : Ω × Ω × Ω → ℝ}

structure ValidDraw {V : Type*} [LinearOrder V] (q : ℝ)
    (color : Ω × Ω × Ω → Bool) (weight : Ω × Ω × Ω → ℝ) (x : SeedIndex V → Ω) : Prop where
  symmetric : ∀ i j, color (edgeSeed i j x) = color (edgeSeed j i x) ∧
    weight (edgeSeed i j x) = weight (edgeSeed j i x)
  cap : ∀ i j, i ≠ j → color (edgeSeed i j x) = true → weight (edgeSeed i j x) ≤ q
  triangle : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    color (edgeSeed i j x) = color (edgeSeed i k x) →
    color (edgeSeed i j x) = color (edgeSeed j k x) →
    1 ≤ weight (edgeSeed i j x) + weight (edgeSeed i k x) + weight (edgeSeed j k x)

theorem draw_valid {V : Type*} [LinearOrder V] [Fintype V]
    (M : FeasibleDecoratedModel μ q color weight) :
    ∀ᵐ x ∂seedLaw μ (SeedIndex V), ValidDraw q color weight x := by
  have hsym : ∀ᵐ x ∂seedLaw μ (SeedIndex V), ∀ i j : V,
      color (edgeSeed i j x) = color (edgeSeed j i x) ∧
        weight (edgeSeed i j x) = weight (edgeSeed j i x) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · subst j
      exact Filter.Eventually.of_forall fun _ => ⟨rfl,rfl⟩
    · have hp := select_coordinates μ (edgeSlots i j) (edgeSlots_injective hij)
      filter_upwards [hp.quasiMeasurePreserving.ae M.symmetric] with x hx
      rw [edgeSeed_symm i j]
      exact hx
  have hcap : ∀ᵐ x ∂seedLaw μ (SeedIndex V), ∀ i j : V,
      i ≠ j → color (edgeSeed i j x) = true → weight (edgeSeed i j x) ≤ q := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · subst j
      exact Filter.Eventually.of_forall fun _ hd => (hd rfl).elim
    · have hp := select_coordinates μ (edgeSlots i j) (edgeSlots_injective hij)
      filter_upwards [hp.quasiMeasurePreserving.ae M.cap] with x hx
      exact fun _ => hx
  have htriangle : ∀ᵐ x ∂seedLaw μ (SeedIndex V), ∀ i j k : V, i ≠ j → i ≠ k → j ≠ k →
      color (edgeSeed i j x) = color (edgeSeed i k x) →
      color (edgeSeed i j x) = color (edgeSeed j k x) →
      1 ≤ weight (edgeSeed i j x) + weight (edgeSeed i k x) + weight (edgeSeed j k x) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun k => ?_
    by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · have hp := select_coordinates μ (triangleSlots i j k) (triangleSlots_injective h.1 h.2.1 h.2.2)
      filter_upwards [hp.quasiMeasurePreserving.ae M.triangle] with x hx
      exact fun _ _ _ => hx
    · exact Filter.Eventually.of_forall fun _ hij hik hjk => (h ⟨hij,hik,hjk⟩).elim
  filter_upwards [hsym,hcap,htriangle] with x hx₁ hx₂ hx₃
  exact ⟨hx₁,hx₂,hx₃⟩

def cover_of_draw {V : Type*} [LinearOrder V] {x : SeedIndex V → Ω}
    (M : FeasibleDecoratedModel μ q color weight) (hx : ValidDraw q color weight x) :
    FiniteCover V where
  color i j := color (edgeSeed i j x)
  weight i j := weight (edgeSeed i j x)
  color_symm i j := (hx.symmetric i j).1
  weight_symm i j := (hx.symmetric i j).2
  weight_nonneg i j := (M.weight_bound (edgeSeed i j x)).1
  weight_le_one i j := (M.weight_bound (edgeSeed i j x)).2
  triangle {u v w} := hx.triangle u v w

end FeasibleDecoratedModel

#print axioms FeasibleDecoratedModel.draw_valid
#print axioms FeasibleDecoratedModel.cover_of_draw

end Jacobson.EffectiveSupport.Sampling

import Jacobson.PentagonBadGeometry
import Mathlib.Tactic

namespace Jacobson.Pentagon.BadModel
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

variable (P : Fin 5 → Type*) [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
variable (B : Type*) [Fintype B] [DecidableEq B]
variable (χ : Coloring (Vertex P B))

def sampleWeight (x : Sample P) : ℝ :=
  FiniteSampling.productWeight P (FiniteSampling.uniformCoordinate P) x

theorem sampleWeight_nonnegative (x : Sample P) : 0 ≤ sampleWeight P x :=
  FiniteSampling.productWeight_nonnegative P _ (FiniteSampling.uniformCoordinate_nonnegative P) x

theorem selected_sample_load_bound (s : ℝ) (hs : 0 ≤ s)
    (c : Color) (bad : B) (x : Sample P)
    (pred : RootPair → Prop) [DecidablePred pred]
    (event : Prop) [Decidable event] (i : Fin 5)
    (hinc : ∀ p, pred p → event ∧ (p.val.1 = i ∨ p.val.2 = i)) :
    (∑ p, if pred p then badMass P B χ s c bad x p else 0) ≤
      if event then s*sampleWeight P x else 0 := by
  have hscalar : 0 ≤ s*sampleWeight P x := mul_nonneg hs (sampleWeight_nonnegative P x)
  by_cases hevent : event
  · rw [if_pos hevent]
    let S := (matching P B χ bad x).filter (fun p => p.val.1 = i ∨ p.val.2 = i)
    have hpoint (p : RootPair) :
        (if pred p then badMass P B χ s c bad x p else 0) ≤
          if p ∈ S then s*sampleWeight P x else 0 := by
      by_cases hp : pred p
      · rw [if_pos hp]
        unfold badMass
        split_ifs with hsel hm
        · exact le_rfl
        · exact (hm (mem_filter.mpr ⟨hsel.1,(hinc p hp).2⟩)).elim
        · exact hscalar
        · exact le_rfl
      · rw [if_neg hp]
        split_ifs <;> first | exact hscalar | exact le_rfl
    calc
      _ ≤ ∑ p : RootPair, if p ∈ S then s*sampleWeight P x else 0 :=
        Finset.sum_le_sum (fun p _ => hpoint p)
      _ = (S.card : ℝ)*(s*sampleWeight P x) := by simp
      _ ≤ s*sampleWeight P x := by
        have hc : (S.card : ℝ) ≤ 1 := by exact_mod_cast matching_vertex_capacity P B χ bad x i
        simpa using mul_le_mul_of_nonneg_right hc hscalar
  · rw [if_neg hevent]
    have hp (p : RootPair) : ¬ pred p := fun h => hevent (hinc p h).1
    simp only [if_neg (hp _),Finset.sum_const_zero,le_refl]

def badLoad (s : ℝ) (c : Color) (f : Edge (Vertex P B)) : ℝ :=
  ∑ bad : B, ∑ x : Sample P, ∑ p : RootPair,
    if Incident f (badTriangle P B bad x p) then badMass P B χ s c bad x p else 0

theorem bad_good_sample_load (s : ℝ) (hs : 0 ≤ s) (c : Color)
    (bad b : B) (i : Fin 5) (a : P i) (x : Sample P) :
    (∑ p, if Incident (badGoodEdge P B b i a) (badTriangle P B bad x p)
      then badMass P B χ s c bad x p else 0) ≤
      if bad = b ∧ x i = a then s*sampleWeight P x else 0 := by
  apply selected_sample_load_bound P B χ s hs c bad x _ _ i
  intro p hp
  have h := (bad_good_incident P B b bad i a x p).mp hp
  exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩

theorem good_good_sample_load (s : ℝ) (hs : 0 ≤ s) (c : Color)
    (bad : B) (i j : Fin 5) (a : P i) (b : P j)
    (hab : (Sigma.mk i a : Good P) ≠ Sigma.mk j b) (x : Sample P) :
    (∑ p, if Incident (goodPairEdge P B (Sigma.mk i a) (Sigma.mk j b) hab)
      (badTriangle P B bad x p) then badMass P B χ s c bad x p else 0) ≤
      if x i = a ∧ x j = b then s*sampleWeight P x else 0 := by
  apply selected_sample_load_bound P B χ s hs c bad x _ _ i
  intro p hp
  have h := (good_good_incident P B i j a b hab bad x p).mp hp
  exact ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩

theorem bad_good_load_bound [∀ i, Nonempty (P i)]
    (s : ℝ) (hs : 0 ≤ s) (c : Color) (b : B) (i : Fin 5) (a : P i) :
    badLoad P B χ s c (badGoodEdge P B b i a) ≤ s/(Fintype.card (P i) : ℝ) := by
  calc
    _ ≤ ∑ bad : B, ∑ x : Sample P, if bad = b ∧ x i = a then s*sampleWeight P x else 0 :=
      Finset.sum_le_sum (fun bad _ => Finset.sum_le_sum
        (fun x _ => bad_good_sample_load P B χ s hs c bad b i a x))
    _ = ∑ x : Sample P, if x i = a then s*sampleWeight P x else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x i = a <;> simp [hx]
    _ = s*(∑ x : Sample P, if x i = a then sampleWeight P x else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp
    _ = s/(Fintype.card (P i) : ℝ) := by
      unfold sampleWeight
      rw [FiniteSampling.coordinate_marginal P _ (FiniteSampling.uniformCoordinate_total P) i a]
      unfold FiniteSampling.uniformCoordinate
      ring

theorem good_good_load_bound [∀ i, Nonempty (P i)]
    (s : ℝ) (hs : 0 ≤ s) (c : Color) (i j : Fin 5) (hij : i ≠ j)
    (a : P i) (b : P j) (hab : (Sigma.mk i a : Good P) ≠ Sigma.mk j b) :
    badLoad P B χ s c (goodPairEdge P B (Sigma.mk i a) (Sigma.mk j b) hab) ≤
      (Fintype.card B : ℝ)*s/((Fintype.card (P i) : ℝ)*(Fintype.card (P j) : ℝ)) := by
  have hsingle : (∑ x : Sample P, if x i = a ∧ x j = b then s*sampleWeight P x else 0) =
      s/((Fintype.card (P i) : ℝ)*(Fintype.card (P j) : ℝ)) := by
    calc
      _ = s*(∑ x : Sample P, if x i = a ∧ x j = b then sampleWeight P x else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        split_ifs <;> simp
      _ = _ := by
        unfold sampleWeight
        rw [FiniteSampling.two_coordinate_marginal P _ (FiniteSampling.uniformCoordinate_total P) i j hij a b]
        unfold FiniteSampling.uniformCoordinate
        ring
  calc
    _ ≤ ∑ _bad : B, ∑ x : Sample P, if x i = a ∧ x j = b then s*sampleWeight P x else 0 :=
      Finset.sum_le_sum (fun bad _ => Finset.sum_le_sum
        (fun x _ => good_good_sample_load P B χ s hs c bad i j a b hab x))
    _ = _ := by rw [hsingle]; simp; ring

end
end Jacobson.Pentagon.BadModel


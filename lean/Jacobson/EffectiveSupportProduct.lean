import Jacobson.EffectiveSupport
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators

namespace Jacobson.EffectiveSupport

/-- Finite matching weights indexed by the two orientations of each edge. -/
structure MatchingWeights (α : Type*) [Fintype α] where
  weight : α → α → ℝ
  nonnegative : ∀ i j, 0 ≤ weight i j
  symmetric : ∀ i j, weight i j = weight j i
  capacity : ∀ i, ∑ j, weight i j ≤ 1

namespace MatchingWeights

variable {α β : Type*} [Fintype α] [Fintype β]

noncomputable def load (A : MatchingWeights α) (i : α) : ℝ := ∑ j, A.weight i j

theorem load_nonneg (A : MatchingWeights α) (i : α) : 0 ≤ A.load i :=
  Finset.sum_nonneg fun j _ => A.nonnegative i j

theorem slack_nonneg (A : MatchingWeights α) (i : α) : 0 ≤ 1 - A.load i :=
  sub_nonneg.mpr (A.capacity i)

theorem coverBound (A : MatchingWeights α) (f : α → ℝ)
    (hf : ∀ i j, 0 < A.weight i j → 1 ≤ f i + f j) :
    (∑ i, A.load i) / 2 ≤ ∑ i, A.load i * f i := by
  have h (i j : α) : A.weight i j ≤ A.weight i j * (f i + f j) := by
    by_cases hw : 0 < A.weight i j
    · have hh := mul_le_mul_of_nonneg_left (hf i j hw) hw.le
      simpa only [mul_one] using hh
    · have hzero : A.weight i j = 0 :=
        le_antisymm (le_of_not_gt hw) (A.nonnegative i j)
      simp [hzero]
  have hsum : (∑ i, ∑ j, A.weight i j) ≤ ∑ i, ∑ j, A.weight i j * (f i + f j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
  have hleft : (∑ i, ∑ j, A.weight i j * f i) = ∑ i, A.load i * f i := by
    simp only [load, Finset.sum_mul]
  have hright : (∑ i, ∑ j, A.weight i j * f j) = ∑ i, A.load i * f i := by
    rw [Finset.sum_comm]
    simp only [A.symmetric _ _, hleft]
  rw [show (∑ i, ∑ j, A.weight i j) = ∑ i, A.load i by rfl] at hsum
  simp only [mul_add, Finset.sum_add_distrib, hleft, hright] at hsum
  linarith only [hsum]

private theorem load_mix_le_one (a b : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) :
    a + (1-a)*b ≤ 1 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

/-- Weighted Cartesian product matching. The first coordinate matching is used on
each slice. The second one is scaled by the remaining first coordinate capacity. -/
theorem productCoverBound (A : MatchingWeights α) (B : MatchingWeights β)
    (cover : α → β → ℝ) (hcover : ∀ i j, 0 ≤ cover i j)
    (hA : ∀ i i' j, 0 < A.weight i i' → 1 ≤ cover i j + cover i' j)
    (hB : ∀ i j j', 0 < B.weight j j' → 1 ≤ cover i j + cover i j') :
    ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) -
      (∑ i, (1-A.load i)) * (∑ j, (1-B.load j))) / 2 ≤ ∑ i, ∑ j, cover i j := by
  have h₁ (j : β) := A.coverBound (fun i => cover i j) (fun i i' hw => hA i i' j hw)
  have h₂ (i : α) := B.coverBound (cover i) (fun j j' hw => hB i j j' hw)
  have h₁' : (Fintype.card β : ℝ) * ((∑ i, A.load i) / 2) ≤
      ∑ i, ∑ j, A.load i * cover i j := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h₁ j)
    rw [Finset.sum_comm] at h
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h
  have h₂' : (∑ i, (1-A.load i)) * ((∑ j, B.load j) / 2) ≤
      ∑ i, ∑ j, (1-A.load i) * B.load j * cover i j := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (h₂ i) (A.slack_nonneg i))
    simpa only [Finset.sum_mul, Finset.mul_sum, mul_assoc] using h
  have hcap (i : α) (j : β) :
      A.load i * cover i j + (1-A.load i) * B.load j * cover i j ≤ cover i j := by
    have h := mul_le_mul_of_nonneg_right
      (load_mix_le_one _ _ (A.capacity i) (B.capacity j)) (hcover i j)
    simpa only [load, add_mul, one_mul] using h
  have hcapSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hcap i j))
  simp only [Finset.sum_add_distrib] at hcapSum
  have htotal : ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) -
      (∑ i, (1-A.load i)) * (∑ j, (1-B.load j))) / 2 =
      (Fintype.card β : ℝ) * ((∑ i, A.load i) / 2) +
      (∑ i, (1-A.load i)) * ((∑ j, B.load j) / 2) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    ring
  rw [htotal]
  exact (add_le_add h₁' h₂').trans hcapSum

end MatchingWeights

/-- The constant mass per oriented adjacency in a finite class. -/
noncomputable def uniformMatching {α : Type*} [Fintype α] (adj : α → α → Bool)
    (hsym : ∀ i j, adj i j = adj j i) : MatchingWeights α where
  weight i j := if adj i j then 1/(Fintype.card α : ℝ) else 0
  nonnegative i j := by
    split <;> positivity
  symmetric i j := by rw [hsym i j]
  capacity i := by
    calc
      (∑ j, if adj i j then 1/(Fintype.card α : ℝ) else 0) ≤
          ∑ _j : α, 1/(Fintype.card α : ℝ) := Finset.sum_le_sum fun j _ => by
        split
        · exact le_rfl
        · positivity
      _ ≤ 1 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
        by_cases hc : (Fintype.card α : ℝ) = 0
        · simp [hc]
        · rw [div_self hc]

/-- The explicit two-class estimate. Its inputs are the inner blue
adjacencies, cross colors and cross weights, and the two-edge inequalities
obtained by using the internal cap in the blue triangle-cover constraint. -/
theorem blueCrossSupport {α β : Type*} [Fintype α] [Fintype β]
    (blueA : α → α → Bool) (blueB : β → β → Bool)
    (symA : ∀ i i', blueA i i' = blueA i' i) (symB : ∀ j j', blueB j j' = blueB j' j)
    (blueCross : α → β → Bool) (w : α → β → ℝ) {d : ℝ} (hd : 0 < d)
    (hw : ∀ i j, 0 ≤ w i j)
    (hA : ∀ i i' j, blueA i i'=true → blueCross i j=true → blueCross i' j=true →
      d ≤ w i j + w i' j)
    (hB : ∀ i j j', blueB j j'=true → blueCross i j=true → blueCross i j'=true →
      d ≤ w i j + w i j') :
    ((Fintype.card α : ℝ)*(Fintype.card β : ℝ) -
      (∑ i, (1-(uniformMatching blueA symA).load i)) *
        (∑ j, (1-(uniformMatching blueB symB).load j))) / 2 -
      (∑ i, ∑ j, if blueCross i j then (0:ℝ) else 1) ≤
      ∑ i, ∑ j, if blueCross i j then clipped d (w i j) else 0 := by
  let A := uniformMatching blueA symA
  let B := uniformMatching blueB symB
  let f : α → β → ℝ := fun i j => if blueCross i j then clipped d (w i j) else 1
  have hclip (i j) : 0 ≤ clipped d (w i j) :=
    le_min (div_nonneg (hw i j) hd.le) zero_le_one
  have hf (i j) : 0 ≤ f i j := by
    dsimp [f]
    split <;> first | exact hclip i j | exact zero_le_one
  have hfA (i i' : α) (j : β) (hi : 0 < A.weight i i') : 1 ≤ f i j + f i' j := by
    have hAi : blueA i i' = true := by
      by_contra h
      simp [A, uniformMatching, h] at hi
    dsimp [f]
    by_cases h₁ : blueCross i j = true <;> by_cases h₂ : blueCross i' j = true <;>
      simp [h₁, h₂]
    · exact clipped_pair_ge_one hd (hw i j) (hw i' j) (hA i i' j hAi h₁ h₂)
    · linarith only [hclip i j]
    · linarith only [hclip i' j]
  have hfB (i : α) (j j' : β) (hj : 0 < B.weight j j') : 1 ≤ f i j + f i j' := by
    have hBj : blueB j j' = true := by
      by_contra h
      simp [B, uniformMatching, h] at hj
    dsimp [f]
    by_cases h₁ : blueCross i j = true <;> by_cases h₂ : blueCross i j' = true <;>
      simp [h₁, h₂]
    · exact clipped_pair_ge_one hd (hw i j) (hw i j') (hB i j j' hBj h₁ h₂)
    · linarith only [hclip i j]
    · linarith only [hclip i j']
  have hbound := A.productCoverBound B f hf hfA hfB
  have hsum : (∑ i, ∑ j, f i j) =
      (∑ i, ∑ j, if blueCross i j then clipped d (w i j) else 0) +
      (∑ i, ∑ j, if blueCross i j then (0:ℝ) else 1) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [f]
    split <;> simp
  rw [hsum] at hbound
  linarith only [hbound]

#print axioms MatchingWeights.productCoverBound
#print axioms blueCrossSupport

end Jacobson.EffectiveSupport

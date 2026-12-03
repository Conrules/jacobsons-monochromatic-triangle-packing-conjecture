import Jacobson.EffectiveSupportGreedy
import Jacobson.PentagonFinite
import Mathlib.Data.Fintype.Pi

namespace Jacobson.EffectiveSupport

def NoMonochromaticTriangle {V : Type*} (adj color : V → V → Bool) : Prop :=
  ∀ ⦃u v w⦄, adj u v = true → adj u w = true → adj v w = true →
    ¬ (color u v = color u w ∧ color u v = color v w)

private theorem three_equal :
    ∀ word : Fin 5 → Bool, ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      word i = word j ∧ word i = word k := by decide

private theorem same_of_ne_color : ∀ a b c : Bool, b ≠ a → c ≠ a → b = c := by decide

/-- In a two-colored six-clique, a vertex has three incident edges of
one color. Either one of their other ends completes that color triangle,
or those three ends form a triangle in the other color. -/
theorem ramsey_six (color : Fin 6 → Fin 6 → Bool) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      color i j = color i k ∧ color i j = color j k := by
  obtain ⟨i, j, k, hij, hik, hjk, h₁, h₂⟩ :=
    three_equal (fun i => color 0 i.succ)
  have h₁' : color 0 i.succ = color 0 j.succ := h₁
  have h₂' : color 0 i.succ = color 0 k.succ := h₂
  by_cases h₃ : color i.succ j.succ = color 0 i.succ
  · exact ⟨0, i.succ, j.succ, (Fin.succ_ne_zero _).symm, (Fin.succ_ne_zero _).symm,
      fun e => hij (Fin.succ_injective _ e), h₁', h₃.symm⟩
  by_cases h₄ : color i.succ k.succ = color 0 i.succ
  · exact ⟨0, i.succ, k.succ, (Fin.succ_ne_zero _).symm, (Fin.succ_ne_zero _).symm,
      fun e => hik (Fin.succ_injective _ e), h₂', h₄.symm⟩
  by_cases h₅ : color j.succ k.succ = color 0 i.succ
  · exact ⟨0, j.succ, k.succ, (Fin.succ_ne_zero _).symm, (Fin.succ_ne_zero _).symm,
      fun e => hjk (Fin.succ_injective _ e), h₁'.symm.trans h₂', h₁'.symm.trans h₅.symm⟩
  · exact ⟨i.succ, j.succ, k.succ, fun e => hij (Fin.succ_injective _ e),
      fun e => hik (Fin.succ_injective _ e), fun e => hjk (Fin.succ_injective _ e),
      same_of_ne_color _ _ _ h₃ h₄, same_of_ne_color _ _ _ h₃ h₅⟩

theorem GreedyPartition.size_le_five {V : Type*} [Fintype V] {adj color : V → V → Bool}
    {C : Finset V} (P : GreedyPartition adj C) (hnm : NoMonochromaticTriangle adj color) :
    P.size ≤ 5 := by
  by_contra h
  have hs : 6 ≤ P.size := by omega
  let lift := Fin.castLE hs
  let roots := P.root ∘ lift
  obtain ⟨i, j, k, hij, hik, hjk, he₁, he₂⟩ := ramsey_six (fun i j => color (roots i) (roots j))
  have hdiff {i j} (hne : i ≠ j) : lift i ≠ lift j := fun he => hne (Fin.castLE_injective hs he)
  exact hnm (P.root_adj (hdiff hij)) (P.root_adj (hdiff hik))
    (P.root_adj (hdiff hjk)) ⟨he₁, he₂⟩

private def encodeFive (color : Fin 5 → Fin 5 → Bool) : Fin 10 → Bool :=
  ![color 0 1, color 0 2, color 0 3, color 0 4, color 1 2,
    color 1 3, color 1 4, color 2 3, color 2 4, color 3 4]

private def decodeFive (w : Fin 10 → Bool) : Fin 5 → Fin 5 → Bool :=
  ![![false, w 0, w 1, w 2, w 3],
    ![w 0, false, w 4, w 5, w 6],
    ![w 1, w 4, false, w 7, w 8],
    ![w 2, w 5, w 7, false, w 9],
    ![w 3, w 6, w 8, w 9, false]]

private theorem decode_encode_eq (color : Fin 5 → Fin 5 → Bool)
    (hsym : ∀ i j, color i j = color j i) (i j : Fin 5) (hne : i ≠ j) :
    decodeFive (encodeFive color) i j = color i j := by
  fin_cases i <;> fin_cases j <;> first | contradiction | rfl | exact hsym _ _

private def LegalFive (color : Fin 5 → Fin 5 → Bool) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    ¬ (color i j = color i k ∧ color i j = color j k)

private instance (color : Fin 5 → Fin 5 → Bool) : Decidable (LegalFive color) :=
  inferInstanceAs (Decidable (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    ¬ (color i j = color i k ∧ color i j = color j k)))

private def CycleOrder (color : Fin 5 → Fin 5 → Bool) (f : Fin 5 → Fin 5) : Prop :=
  (∀ i j, f i = f j → i = j) ∧ ∀ i j, i ≠ j → color (f i) (f j) = Pentagon.red i j

private instance (color : Fin 5 → Fin 5 → Bool) (f : Fin 5 → Fin 5) :
    Decidable (CycleOrder color f) :=
  inferInstanceAs (Decidable ((∀ i j, f i = f j → i = j) ∧
    ∀ i j, i ≠ j → color (f i) (f j) = Pentagon.red i j))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem possibleFiveCycles :
    ∀ w : Fin 10 → Bool, LegalFive (decodeFive w) →
      ∃ i j k l : Fin 5, CycleOrder (decodeFive w) ![0, i, j, k, l] := by decide

/-- A symmetric two-colored five-clique with no monochromatic triangle
can be indexed so that the true color is the cycle color. -/
theorem complement_cycles (color : Fin 5 → Fin 5 → Bool)
    (hsym : ∀ i j, color i j = color j i)
    (hnm : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ¬ (color i j = color i k ∧ color i j = color j k)) :
    ∃ e : Fin 5 ≃ Fin 5, ∀ i j, i ≠ j → color (e i) (e j) = Pentagon.red i j := by
  have hlegal : LegalFive (decodeFive (encodeFive color)) := by
    intro i j k hij hik hjk
    rw [decode_encode_eq color hsym i j hij, decode_encode_eq color hsym i k hik,
      decode_encode_eq color hsym j k hjk]
    exact hnm i j k hij hik hjk
  obtain ⟨i, j, k, l, hcycle⟩ := possibleFiveCycles (encodeFive color) hlegal
  let f : Fin 5 → Fin 5 := ![0, i, j, k, l]
  have hinj : Function.Injective f := fun _ _ => hcycle.1 _ _
  let e := Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨e, fun i j hne => ?_⟩
  have hc := hcycle.2 i j hne
  rwa [decode_encode_eq color hsym _ _ (fun he => hne (hinj he))] at hc

/-- The degree-two test used by the pentagon certificate enumerator. -/
def redRegularFive (color : Fin 5 → Fin 5 → Bool) : Prop :=
  ∀ i, (∑ j : Fin 5, if j=i then (0:ℕ) else if color i j then 1 else 0) = 2

instance (color : Fin 5 → Fin 5 → Bool) : Decidable (redRegularFive color) := by
  unfold redRegularFive
  infer_instance

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem regular_five_legal :
    ∀ w : Fin 10 → Bool, redRegularFive (decodeFive w) → LegalFive (decodeFive w) := by decide

private theorem regular_template : redRegularFive Pentagon.red := by decide

/-- The arithmetic certificate's labelled degree test recognizes exactly
the pair of complementary five cycles. Diagonal colors are irrelevant. -/
theorem pentagon_pattern_iff_regular (color : Fin 5 → Fin 5 → Bool)
    (hsym : ∀ i j, color i j = color j i) :
    (∃ e : Fin 5 ≃ Fin 5, ∀ i j, i ≠ j → color (e i) (e j) = Pentagon.red i j) ↔
      redRegularFive color := by
  constructor
  · rintro ⟨e,he⟩ i
    obtain ⟨r,rfl⟩ := e.surjective i
    let f (j : Fin 5) : ℕ := if j=e r then 0 else if color (e r) j then 1 else 0
    change (∑ j, f j) = 2
    rw [← Equiv.sum_comp e f]
    have hp (j : Fin 5) : f (e j) = if j=r then 0 else if Pentagon.red r j then 1 else 0 := by
      by_cases hj : j=r
      · simp [f,hj]
      · simp only [f,if_neg (e.injective.ne hj),if_neg hj,he r j (Ne.symm hj)]
    simp only [Function.comp_apply,hp]
    exact regular_template r
  · intro hreg
    have hd : redRegularFive (decodeFive (encodeFive color)) := by
      intro i
      have he (j : Fin 5) : (if j=i then (0:ℕ) else
          if decodeFive (encodeFive color) i j then 1 else 0) =
          if j=i then (0:ℕ) else if color i j then 1 else 0 := by
        by_cases hj : j=i
        · simp [hj]
        · simp only [if_neg hj,decode_encode_eq color hsym i j (Ne.symm hj)]
      simp only [he]
      exact hreg i
    have hlegal := regular_five_legal (encodeFive color) hd
    apply complement_cycles color hsym
    intro i j k hij hik hjk
    simpa only [decode_encode_eq color hsym i j hij,decode_encode_eq color hsym i k hik,
      decode_encode_eq color hsym j k hjk] using hlegal i j k hij hik hjk

private theorem unique_attachment_bits :
    ∀ (word : Fin 5 → Bool) (i : Fin 5),
      (∀ j k, j ≠ i → k ≠ i → j ≠ k →
        ¬ (word j = word k ∧ word j = Pentagon.red j k)) →
      Pentagon.Clone word i := by decide

section Attachments

variable {V : Type*} {adj color : V → V → Bool}
variable (root : Fin 5 → V)
variable (hnm : NoMonochromaticTriangle adj color)
variable (hrootAdj : ∀ {i j}, i ≠ j → adj (root i) (root j) = true)
variable (hrootColor : ∀ {i j}, i ≠ j → color (root i) (root j) = Pentagon.red i j)

include hnm hrootAdj hrootColor in
/-- A vertex missing a single root has exactly that root's remaining
four-color word. -/
theorem good_word_is_clone {i : Fin 5} {v : V}
    (hgood : ∀ j, j ≠ i → adj (root j) v = true)
    (hsymAdj : ∀ u v, adj u v = adj v u) :
    Pentagon.Clone (fun j => color v (root j)) i := by
  apply unique_attachment_bits
  intro j k hji hki hjk
  rw [← hrootColor hjk]
  apply hnm
  · rw [hsymAdj]
    exact hgood j hji
  · rw [hsymAdj]
    exact hgood k hki
  · exact hrootAdj hjk

end Attachments

#print axioms ramsey_six
#print axioms GreedyPartition.size_le_five
#print axioms complement_cycles
#print axioms pentagon_pattern_iff_regular
#print axioms good_word_is_clone

end Jacobson.EffectiveSupport

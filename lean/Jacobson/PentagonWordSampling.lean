import Jacobson.PentagonFiniteSampling
import Mathlib.Tactic

namespace Jacobson.Pentagon.FiniteSampling
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

variable (P : Fin 5 → Type*) [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]

def sampleWord (bits : ∀ i, P i → Bool) (x : ∀ i, P i) : Vertex → Bool := fun i => bits i (x i)

def bitProbability (μ : ∀ i, P i → ℝ) (bits : ∀ i, P i → Bool) (i : Fin 5) : ℝ :=
  ∑ a, if bits i a then μ i a else 0

theorem bitProbability_range (μ : ∀ i, P i → ℝ) (bits : ∀ i, P i → Bool)
    (hμ : ∀ i a, 0 ≤ μ i a) (htotal : ∀ i, (∑ a, μ i a) = 1) (i : Fin 5) :
    0 ≤ bitProbability P μ bits i ∧ bitProbability P μ bits i ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun a _ => by split_ifs <;> first | exact hμ i a | exact le_rfl)
  · rw [← htotal i]
    apply Finset.sum_le_sum
    intro a _
    by_cases h : bits i a <;> simp [h,hμ i a]

theorem bit_mass (μ : ∀ i, P i → ℝ) (bits : ∀ i, P i → Bool)
    (htotal : ∀ i, (∑ a, μ i a) = 1) (i : Fin 5) (b : Bool) :
    (∑ a, if bits i a = b then μ i a else 0) =
      if b then bitProbability P μ bits i else 1-bitProbability P μ bits i := by
  cases b
  · have hs : (∑ a, if bits i a = false then μ i a else 0)+bitProbability P μ bits i = 1 := by
      rw [← htotal i]
      unfold bitProbability
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      cases h : bits i a <;> simp [h]
    simpa using (show (∑ a, if bits i a = false then μ i a else 0) =
      1-bitProbability P μ bits i by linarith)
  · simp [bitProbability]

theorem wordProbability_product (q : Fin 5 → ℝ) (w : Vertex → Bool) :
    (∏ i, if w i then q i else 1-q i) = wordProbability (q 0) (q 1) (q 2) (q 3) (q 4) w := by
  have hn : ([0,1,2,3,4] : List (Fin 5)).Nodup := by decide
  have hu : ([0,1,2,3,4] : List (Fin 5)).toFinset = Finset.univ := by decide
  rw [← hu,List.prod_toFinset _ hn]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
  unfold wordProbability
  ring

theorem sampleWord_law (μ : ∀ i, P i → ℝ) (bits : ∀ i, P i → Bool)
    (htotal : ∀ i, (∑ a, μ i a) = 1) (w : Vertex → Bool) :
    (∑ x, if sampleWord P bits x = w then productWeight P μ x else 0) =
      wordProbability (bitProbability P μ bits 0) (bitProbability P μ bits 1)
        (bitProbability P μ bits 2) (bitProbability P μ bits 3) (bitProbability P μ bits 4) w := by
  have heq (x : ∀ i, P i) : sampleWord P bits x = w ↔ ∀ i, bits i (x i) = w i :=
    ⟨fun h i => congrFun h i,fun h => funext h⟩
  have hp (x : ∀ i, P i) :
      (if sampleWord P bits x = w then productWeight P μ x else 0) =
      ∏ i, if bits i (x i) = w i then μ i (x i) else 0 := by
    by_cases hx : sampleWord P bits x = w
    · have hh := (heq x).mp hx
      simp [hx,hh,productWeight]
    · have hn : ¬ ∀ i, bits i (x i) = w i := fun hh => hx ((heq x).mpr hh)
      obtain ⟨i,hi⟩ := not_forall.mp hn
      rw [if_neg hx]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact if_neg hi
  simp_rw [hp]
  rw [← Fintype.prod_sum (κ := P) (fun i a => if bits i a = w i then μ i a else 0)]
  simp_rw [bit_mass P μ bits htotal]
  exact wordProbability_product _ _

theorem coordinate_expectation (μ : ∀ i, P i → ℝ)
    (htotal : ∀ i, (∑ a, μ i a) = 1) (i : Fin 5) (f : P i → ℝ) :
    (∑ x, productWeight P μ x*f (x i)) = ∑ a, μ i a*f a :=
  finite_expectation_pushforward (productWeight P μ) (fun x => x i) (μ i) f
    (coordinate_marginal P μ htotal i)

theorem expectedCloneDistance_coordinates
    (μ : ∀ i, P i → ℝ) (bits : ∀ i, P i → Bool)
    (htotal : ∀ i, (∑ a, μ i a) = 1) (r : Vertex) :
    expectedCloneDistance (bitProbability P μ bits 0) (bitProbability P μ bits 1)
      (bitProbability P μ bits 2) (bitProbability P μ bits 3) (bitProbability P μ bits 4) r =
      ∑ j, ∑ a : P j, μ j a*(if j = r then (0 : ℝ) else if bits j a = red r j then 0 else 1) := by
  have h := finite_expectation_pushforward (productWeight P μ) (sampleWord P bits)
    (wordProbability (bitProbability P μ bits 0) (bitProbability P μ bits 1)
      (bitProbability P μ bits 2) (bitProbability P μ bits 3) (bitProbability P μ bits 4))
    (fun w => ∑ j, if j = r then (0 : ℝ) else if w j = red r j then 0 else 1)
    (sampleWord_law P μ bits htotal)
  unfold expectedCloneDistance
  rw [← h]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact coordinate_expectation P μ htotal j
    (fun a => if j = r then 0 else if bits j a = red r j then 0 else 1)

def uniformCoordinate (i : Fin 5) (_a : P i) : ℝ := 1/(Fintype.card (P i) : ℝ)

theorem uniformCoordinate_nonnegative (i : Fin 5) (a : P i) :
    0 ≤ uniformCoordinate P i a := by unfold uniformCoordinate; positivity

theorem uniformCoordinate_total [∀ i, Nonempty (P i)] (i : Fin 5) :
    (∑ a, uniformCoordinate P i a) = 1 := by
  have hn : (Fintype.card (P i) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (P i) ≠ 0)
  simp [uniformCoordinate,hn]

theorem uniform_matching_gain [∀ i, Nonempty (P i)]
    (bits : ∀ i, P i → Bool)
    (valid : (∀ i, P i) → RootPair → Prop) [∀ x p, Decidable (valid x p)]
    (d loss : ℝ)
    (hd : ∀ r, d ≤ ∑ j, ∑ a : P j, uniformCoordinate P j a*
      (if j = r then (0 : ℝ) else if bits j a = red r j then 0 else 1))
    (hdeleted : (∑ x, productWeight P (uniformCoordinate P) x*
      ((discardedPartnerMatching (sampleWord P bits) valid x).card : ℝ)) ≤ loss) :
    1+(3/10)*d-loss ≤ ∑ x, productWeight P (uniformCoordinate P) x*
      ((retainedPartnerMatching (sampleWord P bits) valid x).card : ℝ) := by
  let q := bitProbability P (uniformCoordinate P) bits
  have hq (i : Fin 5) : 0 ≤ q i ∧ q i ≤ 1 :=
    bitProbability_range P _ bits (uniformCoordinate_nonnegative P) (uniformCoordinate_total P) i
  apply mean_retained_matching_gain _ _ _ (q 0) (q 1) (q 2) (q 3) (q 4) d loss
    (hq 0) (hq 1) (hq 2) (hq 3) (hq 4) _ _ hdeleted
  · intro r
    rw [expectedCloneDistance_coordinates P _ bits (uniformCoordinate_total P)]
    exact hd r
  · exact sampleWord_law P _ bits (uniformCoordinate_total P)

end
end Jacobson.Pentagon.FiniteSampling

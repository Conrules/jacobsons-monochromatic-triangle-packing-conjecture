import Jacobson.PentagonBadPointwise
import Mathlib.Tactic

namespace Jacobson.Pentagon.BadModel
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable (P : Fin 5 → Type*) [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
  [∀ i, Nonempty (P i)]
variable (B : Type*) [Fintype B] [DecidableEq B]
variable (χ : Coloring (Vertex P B))

def fixedPairEdge (p : RootPair) (a : P p.val.1) (b : P p.val.2) : Edge (Vertex P B) :=
  goodPairEdge P B (Sigma.mk p.val.1 a) (Sigma.mk p.val.2 b)
    (fun h => rootPair_ne p (congrArg Sigma.fst h))

def wrongPairCount (p : RootPair) : ℝ :=
  ∑ a : P p.val.1, ∑ b : P p.val.2,
    if χ (fixedPairEdge P B p a b) = templateColor p.val.1 p.val.2 then 0 else 1

def totalWrongCount : ℝ := ∑ p, wrongPairCount P B χ p

theorem discarded_card_bound (bad : B) (x : Sample P) :
    ((discardedPartnerMatching (attachmentWord P B χ bad) (validPair P B χ) x).card : ℝ) ≤
      ∑ p : RootPair, if validPair P B χ x p then (0 : ℝ) else 1 := by
  have hsub : discardedPartnerMatching (attachmentWord P B χ bad) (validPair P B χ) x ⊆
      univ.filter (fun p => ¬ validPair P B χ x p) := by
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
  have hc := card_le_card hsub
  have heq : (∑ p : RootPair, if validPair P B χ x p then (0 : ℝ) else 1) =
      ((univ.filter (fun p => ¬ validPair P B χ x p)).card : ℝ) := by
    have hp (p : RootPair) : (if validPair P B χ x p then (0 : ℝ) else 1) =
        if ¬ validPair P B χ x p then 1 else 0 := by split_ifs <;> simp_all
    simp_rw [hp]
    exact Finset.sum_boole _ _
  rw [heq]
  exact_mod_cast hc

theorem invalid_pair_expectation_bound (s : ℝ) (hs : 0 < s)
    (hmin : ∀ i, s ≤ (Fintype.card (P i) : ℝ)) (p : RootPair) :
    (∑ x : Sample P, sampleWeight P x*(if validPair P B χ x p then (0 : ℝ) else 1)) ≤
      (1/s^2)*wrongPairCount P B χ p := by
  have hprod : s^2 ≤ (Fintype.card (P p.val.1) : ℝ)*(Fintype.card (P p.val.2) : ℝ) := by
    simpa [pow_two] using mul_le_mul (hmin p.val.1) (hmin p.val.2) hs.le (by positivity)
  have hpoint (a : P p.val.1) (b : P p.val.2) :
      FiniteSampling.uniformCoordinate P p.val.1 a*FiniteSampling.uniformCoordinate P p.val.2 b ≤ 1/s^2 := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (sq_pos_of_pos hs) hprod
    simpa only [FiniteSampling.uniformCoordinate,one_div_mul_one_div] using h
  have h := FiniteSampling.two_coordinate_expectation P (FiniteSampling.uniformCoordinate P)
    (FiniteSampling.uniformCoordinate_total P) p.val.1 p.val.2 (rootPair_ne p)
    (fun a b => if χ (fixedPairEdge P B p a b) = templateColor p.val.1 p.val.2 then 0 else 1)
  change (∑ x, FiniteSampling.productWeight P (FiniteSampling.uniformCoordinate P) x*
    (if χ (fixedPairEdge P B p (x p.val.1) (x p.val.2)) = templateColor p.val.1 p.val.2 then 0 else 1)) ≤ _
  rw [h]
  unfold wrongPairCount
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  apply mul_le_mul_of_nonneg_right (hpoint a b)
  split_ifs <;> norm_num

theorem mean_discarded_bound (s : ℝ) (hs : 0 < s)
    (hmin : ∀ i, s ≤ (Fintype.card (P i) : ℝ)) (bad : B) :
    (∑ x : Sample P, sampleWeight P x*
      ((discardedPartnerMatching (attachmentWord P B χ bad) (validPair P B χ) x).card : ℝ)) ≤
      totalWrongCount P B χ/s^2 := by
  calc
    _ ≤ ∑ x : Sample P, sampleWeight P x*(∑ p : RootPair, if validPair P B χ x p then (0 : ℝ) else 1) :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
        (discarded_card_bound P B χ bad x) (sampleWeight_nonnegative P x))
    _ = ∑ p : RootPair, ∑ x : Sample P, sampleWeight P x*(if validPair P B χ x p then (0 : ℝ) else 1) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ p : RootPair, (1/s^2)*wrongPairCount P B χ p :=
      Finset.sum_le_sum (fun p _ => invalid_pair_expectation_bound P B χ s hs hmin p)
    _ = _ := by unfold totalWrongCount; rw [← Finset.mul_sum]; ring

theorem mean_matching_gain (s d : ℝ) (hs : 0 < s)
    (hmin : ∀ i, s ≤ (Fintype.card (P i) : ℝ)) (bad : B)
    (hd : ∀ r : Fin 5, d ≤ ∑ j, ∑ a : P j, FiniteSampling.uniformCoordinate P j a*
      (if j = r then (0 : ℝ) else if attachmentBits P B χ bad j a = red r j then 0 else 1)) :
    1+(3/10)*d-totalWrongCount P B χ/s^2 ≤
      ∑ x : Sample P, sampleWeight P x*((matching P B χ bad x).card : ℝ) :=
  FiniteSampling.uniform_matching_gain P (attachmentBits P B χ bad) (validPair P B χ)
    d (totalWrongCount P B χ/s^2) hd (mean_discarded_bound P B χ s hs hmin bad)

def badTotal (s : ℝ) (c : Color) : ℝ :=
  ∑ bad : B, ∑ x : Sample P, ∑ p : RootPair, badMass P B χ s c bad x p

theorem badTotal_color_sum (s : ℝ) :
    badTotal P B χ s .red+badTotal P B χ s .blue =
      s*(∑ bad : B, ∑ x : Sample P, sampleWeight P x*((matching P B χ bad x).card : ℝ)) := by
  have hs : badTotal P B χ s .red+badTotal P B χ s .blue =
      ∑ bad : B, ∑ x : Sample P, ∑ p : RootPair,
        (badMass P B χ s .red bad x p+badMass P B χ s .blue bad x p) := by
    simp only [badTotal,Finset.sum_add_distrib]
  rw [hs]
  simp_rw [badMass_color_sum]
  have hp (bad : B) (x : Sample P) :
      (∑ p : RootPair, if p ∈ matching P B χ bad x then s*sampleWeight P x else 0) =
        s*(sampleWeight P x*((matching P B χ bad x).card : ℝ)) := by simp; ring
  change (∑ bad : B, ∑ x : Sample P, ∑ p : RootPair,
    if p ∈ matching P B χ bad x then s*sampleWeight P x else 0) = _
  simp_rw [hp]
  simp_rw [Finset.mul_sum]

theorem badTotal_lower (s d : ℝ) (hs : 0 < s)
    (hmin : ∀ i, s ≤ (Fintype.card (P i) : ℝ))
    (hd : ∀ bad : B, ∀ r : Fin 5, d ≤ ∑ j, ∑ a : P j, FiniteSampling.uniformCoordinate P j a*
      (if j = r then (0 : ℝ) else if attachmentBits P B χ bad j a = red r j then 0 else 1)) :
    (Fintype.card B : ℝ)*s*(1+(3/10)*d-totalWrongCount P B χ/s^2) ≤
      badTotal P B χ s .red+badTotal P B χ s .blue := by
  have h : (Fintype.card B : ℝ)*(1+(3/10)*d-totalWrongCount P B χ/s^2) ≤
      ∑ bad : B, ∑ x : Sample P, sampleWeight P x*((matching P B χ bad x).card : ℝ) := by
    calc
      _ = ∑ _bad : B, (1+(3/10)*d-totalWrongCount P B χ/s^2) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum (fun bad _ => mean_matching_gain P B χ s d hs hmin bad (hd bad))
  rw [badTotal_color_sum P B χ s]
  have hh := mul_le_mul_of_nonneg_left h hs.le
  nlinarith only [hh]

end
end Jacobson.Pentagon.BadModel

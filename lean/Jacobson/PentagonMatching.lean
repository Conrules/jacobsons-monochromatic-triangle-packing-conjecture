import Jacobson.PentagonFinite
import Jacobson.PentagonProductDistances
import Mathlib.Tactic

/-! Actual finite partner matchings and their product-measure gain. -/
namespace Jacobson.Pentagon

open scoped BigOperators

abbrev RootPair := {p : Vertex × Vertex // p.1.val < p.2.val}

instance : Fintype RootPair := inferInstanceAs (Fintype {p : Vertex × Vertex // p.1.val < p.2.val})

instance : DecidableEq RootPair :=
  inferInstanceAs (DecidableEq {p : Vertex × Vertex // p.1.val < p.2.val})

def PairDisjoint (p q : RootPair) : Prop :=
  p.val.1 ≠ q.val.1 ∧ p.val.1 ≠ q.val.2 ∧
  p.val.2 ≠ q.val.1 ∧ p.val.2 ≠ q.val.2

instance (p q : RootPair) : Decidable (PairDisjoint p q) := by
  unfold PairDisjoint
  infer_instance

def IsPartnerMatching (word : Vertex → Bool) (M : Finset RootPair) : Prop :=
  (∀ p ∈ M, Partner word p.val.1 p.val.2) ∧
  (∀ p ∈ M, ∀ q ∈ M, p ≠ q → PairDisjoint p q)

instance (word : Vertex → Bool) (M : Finset RootPair) : Decidable (IsPartnerMatching word M) := by
  have h₁ : Decidable (∀ p ∈ M, Partner word p.val.1 p.val.2) := inferInstance
  have h₂ : Decidable (∀ p ∈ M, ∀ q ∈ M, p ≠ q → PairDisjoint p q) := inferInstance
  exact @instDecidableAnd _ _ h₁ h₂

def matchingWitness (word : Vertex → Bool) : Finset RootPair :=
  if word 0 then
    if word 1 then
      if word 2 then
        if word 3 then
          if word 4 then
            {(⟨(0,1), by decide⟩ : RootPair),(⟨(2,3), by decide⟩ : RootPair)}
          else
            {(⟨(0,1), by decide⟩ : RootPair),(⟨(2,3), by decide⟩ : RootPair)}
        else
          if word 4 then
            {(⟨(0,4), by decide⟩ : RootPair),(⟨(1,2), by decide⟩ : RootPair)}
          else
            {(⟨(0,1), by decide⟩ : RootPair)}
      else
        if word 3 then
          if word 4 then
            {(⟨(0,1), by decide⟩ : RootPair),(⟨(3,4), by decide⟩ : RootPair)}
          else
            {(⟨(0,1), by decide⟩ : RootPair),(⟨(2,4), by decide⟩ : RootPair)}
        else
          if word 4 then
            {(⟨(0,1), by decide⟩ : RootPair)}
          else
            {(⟨(0,1), by decide⟩ : RootPair),(⟨(2,4), by decide⟩ : RootPair)}
    else
      if word 2 then
        if word 3 then
          if word 4 then
            {(⟨(0,4), by decide⟩ : RootPair),(⟨(2,3), by decide⟩ : RootPair)}
          else
            {(⟨(1,4), by decide⟩ : RootPair),(⟨(2,3), by decide⟩ : RootPair)}
        else
          if word 4 then
            {(⟨(0,4), by decide⟩ : RootPair),(⟨(1,3), by decide⟩ : RootPair)}
          else
            {(⟨(1,3), by decide⟩ : RootPair)}
      else
        if word 3 then
          if word 4 then
            {(⟨(0,4), by decide⟩ : RootPair)}
          else
            {(⟨(1,4), by decide⟩ : RootPair)}
        else
          if word 4 then
            {(⟨(0,4), by decide⟩ : RootPair),(⟨(1,3), by decide⟩ : RootPair)}
          else
            {(⟨(1,3), by decide⟩ : RootPair),(⟨(2,4), by decide⟩ : RootPair)}
  else
    if word 1 then
      if word 2 then
        if word 3 then
          if word 4 then
            {(⟨(1,2), by decide⟩ : RootPair),(⟨(3,4), by decide⟩ : RootPair)}
          else
            {(⟨(1,2), by decide⟩ : RootPair)}
        else
          if word 4 then
            {(⟨(0,3), by decide⟩ : RootPair),(⟨(1,2), by decide⟩ : RootPair)}
          else
            {(⟨(0,3), by decide⟩ : RootPair),(⟨(1,2), by decide⟩ : RootPair)}
      else
        if word 3 then
          if word 4 then
            {(⟨(0,2), by decide⟩ : RootPair),(⟨(3,4), by decide⟩ : RootPair)}
          else
            {(⟨(0,2), by decide⟩ : RootPair)}
        else
          if word 4 then
            {(⟨(0,2), by decide⟩ : RootPair)}
          else
            {(⟨(0,3), by decide⟩ : RootPair),(⟨(2,4), by decide⟩ : RootPair)}
    else
      if word 2 then
        if word 3 then
          if word 4 then
            {(⟨(2,3), by decide⟩ : RootPair)}
          else
            {(⟨(1,4), by decide⟩ : RootPair),(⟨(2,3), by decide⟩ : RootPair)}
        else
          if word 4 then
            {(⟨(0,3), by decide⟩ : RootPair)}
          else
            {(⟨(0,3), by decide⟩ : RootPair),(⟨(1,4), by decide⟩ : RootPair)}
      else
        if word 3 then
          if word 4 then
            {(⟨(0,2), by decide⟩ : RootPair),(⟨(3,4), by decide⟩ : RootPair)}
          else
            {(⟨(0,2), by decide⟩ : RootPair),(⟨(1,4), by decide⟩ : RootPair)}
        else
          if word 4 then
            {(⟨(0,2), by decide⟩ : RootPair),(⟨(1,3), by decide⟩ : RootPair)}
          else
            {(⟨(0,2), by decide⟩ : RootPair),(⟨(1,3), by decide⟩ : RootPair)}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem matching_witness_verified :
    ∀ word : Vertex → Bool, IsPartnerMatching word (matchingWitness word) ∧
      (matchingWitness word).card = if ∃ r, Clone word r then 1 else 2 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem partner_matching_exists :
    ∀ word : Vertex → Bool, ∃ M : Finset RootPair,
      IsPartnerMatching word M ∧ M.card = if ∃ r, Clone word r then 1 else 2 := by
  intro word
  exact ⟨matchingWitness word, matching_witness_verified word⟩

noncomputable section

def chosenPartnerMatching (word : Vertex → Bool) : Finset RootPair :=
  Classical.choose (partner_matching_exists word)

theorem chosen_partner_matching_valid (word : Vertex → Bool) :
    IsPartnerMatching word (chosenPartnerMatching word) :=
  (Classical.choose_spec (partner_matching_exists word)).1

theorem chosen_partner_matching_card (word : Vertex → Bool) :
    (chosenPartnerMatching word).card = if ∃ r, Clone word r then 1 else 2 :=
  (Classical.choose_spec (partner_matching_exists word)).2

theorem partner_matching_vertex_capacity (word : Vertex → Bool) (v : Vertex) :
    ((chosenPartnerMatching word).filter (fun p => p.val.1 = v ∨ p.val.2 = v)).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro p hp q hq
  by_contra hne
  have hdis := (chosen_partner_matching_valid word).2
    p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hne
  rcases (Finset.mem_filter.mp hp).2 with hp | hp <;>
    rcases (Finset.mem_filter.mp hq).2 with hq | hq <;>
    simp_all [PairDisjoint]

theorem mean_partner_matching_size (p0 p1 p2 p3 p4 : ℝ) :
    (∑ word : Vertex → Bool, wordProbability p0 p1 p2 p3 p4 word *
      ((chosenPartnerMatching word).card : ℝ)) =
      1+cloneBadProbability p0 p1 p2 p3 p4 := by
  classical
  have hpoint : ∀ word : Vertex → Bool,
      wordProbability p0 p1 p2 p3 p4 word * ((chosenPartnerMatching word).card : ℝ) =
      wordProbability p0 p1 p2 p3 p4 word+
      (if ∀ r, ¬ Clone word r then wordProbability p0 p1 p2 p3 p4 word else 0) := by
    intro word
    rw [chosen_partner_matching_card]
    by_cases hgood : ∃ r, Clone word r
    · have hnot : ¬ ∀ r, ¬ Clone word r := by simpa only [not_forall,not_not] using hgood
      simp [hgood,hnot]
    · have hbad : ∀ r, ¬ Clone word r := by simpa only [not_exists] using hgood
      simp [hgood,hbad]
      ring
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib,word_probability_total]
  congr 1
  rw [← Finset.sum_filter]
  exact bad_probability_polynomial p0 p1 p2 p3 p4

theorem mean_partner_matching_gain (p0 p1 p2 p3 p4 : ℝ)
    (hp0 : 0 ≤ p0 ∧ p0 ≤ 1) (hp1 : 0 ≤ p1 ∧ p1 ≤ 1)
    (hp2 : 0 ≤ p2 ∧ p2 ≤ 1) (hp3 : 0 ≤ p3 ∧ p3 ≤ 1)
    (hp4 : 0 ≤ p4 ∧ p4 ≤ 1)
    (d : ℝ) (hd : ∀ r, d ≤ expectedCloneDistance p0 p1 p2 p3 p4 r) :
    1+(3/10)*d ≤
      ∑ word : Vertex → Bool, wordProbability p0 p1 p2 p3 p4 word *
        ((chosenPartnerMatching word).card : ℝ) := by
  rw [mean_partner_matching_size]
  have h := product_measure_distance_bound p0 p1 p2 p3 p4 hp0 hp1 hp2 hp3 hp4 d hd
  rw [bad_probability_polynomial] at h
  linarith

end
end Jacobson.Pentagon

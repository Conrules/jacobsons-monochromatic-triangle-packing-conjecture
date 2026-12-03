import Jacobson.PentagonMatching
import Mathlib.Tactic

/-! Passing a product-law partner matching to a finite auxiliary sample
space, then deleting the pairs whose cross edges have the wrong colour. -/
namespace Jacobson.Pentagon

open scoped BigOperators

noncomputable section

theorem finite_expectation_pushforward
    {Ω B : Type*} [Fintype Ω] [Fintype B] [DecidableEq B]
    (μ : Ω → ℝ) (value : Ω → B) (law : B → ℝ) (f : B → ℝ)
    (hlaw : ∀ b, (∑ ω, if value ω = b then μ ω else 0) = law b) :
    (∑ ω, μ ω*f (value ω)) = ∑ b, law b*f b := by
  classical
  calc
    (∑ ω, μ ω*f (value ω)) =
        ∑ ω, ∑ b, if value ω = b then μ ω*f b else 0 := by
      apply Finset.sum_congr rfl
      intro ω _
      simp [eq_comm]
    _ = ∑ b, ∑ ω, if value ω = b then μ ω*f b else 0 := Finset.sum_comm
    _ = ∑ b, (∑ ω, if value ω = b then μ ω else 0)*f b := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ω _
      split_ifs <;> simp
    _ = ∑ b, law b*f b := by simp_rw [hlaw]

def retainedPartnerMatching {Ω : Type*} (word : Ω → Vertex → Bool)
    (valid : Ω → RootPair → Prop) [∀ ω p, Decidable (valid ω p)] (ω : Ω) :
    Finset RootPair :=
  (chosenPartnerMatching (word ω)).filter (valid ω)

def discardedPartnerMatching {Ω : Type*} (word : Ω → Vertex → Bool)
    (valid : Ω → RootPair → Prop) [∀ ω p, Decidable (valid ω p)] (ω : Ω) :
    Finset RootPair :=
  (chosenPartnerMatching (word ω)).filter (fun p => ¬ valid ω p)

theorem retained_matching_vertex_capacity
    {Ω : Type*} (word : Ω → Vertex → Bool)
    (valid : Ω → RootPair → Prop) [∀ ω p, Decidable (valid ω p)]
    (ω : Ω) (v : Vertex) :
    ((retainedPartnerMatching word valid ω).filter
      (fun p => p.val.1 = v ∨ p.val.2 = v)).card ≤ 1 := by
  classical
  apply le_trans (Finset.card_le_card ?_) (partner_matching_vertex_capacity (word ω) v)
  intro p hp
  simp only [retainedPartnerMatching,Finset.mem_filter] at hp ⊢
  exact ⟨hp.1.1,hp.2⟩

theorem mean_retained_matching_gain
    {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (word : Ω → Vertex → Bool)
    (valid : Ω → RootPair → Prop) [∀ ω p, Decidable (valid ω p)]
    (p0 p1 p2 p3 p4 d loss : ℝ)
    (hp0 : 0 ≤ p0 ∧ p0 ≤ 1) (hp1 : 0 ≤ p1 ∧ p1 ≤ 1)
    (hp2 : 0 ≤ p2 ∧ p2 ≤ 1) (hp3 : 0 ≤ p3 ∧ p3 ≤ 1)
    (hp4 : 0 ≤ p4 ∧ p4 ≤ 1)
    (hd : ∀ r, d ≤ expectedCloneDistance p0 p1 p2 p3 p4 r)
    (hlaw : ∀ w, (∑ ω, if word ω = w then μ ω else 0) =
      wordProbability p0 p1 p2 p3 p4 w)
    (hdeleted :
      (∑ ω, μ ω*((discardedPartnerMatching word valid ω).card : ℝ)) ≤ loss) :
    1+(3/10)*d-loss ≤
      ∑ ω, μ ω*((retainedPartnerMatching word valid ω).card : ℝ) := by
  have hfull := finite_expectation_pushforward μ word
    (wordProbability p0 p1 p2 p3 p4) (fun w => ((chosenPartnerMatching w).card : ℝ)) hlaw
  have hgain := mean_partner_matching_gain p0 p1 p2 p3 p4 hp0 hp1 hp2 hp3 hp4 d hd
  have hsplit :
      (∑ ω, μ ω*((retainedPartnerMatching word valid ω).card : ℝ)) +
      (∑ ω, μ ω*((discardedPartnerMatching word valid ω).card : ℝ)) =
      ∑ ω, μ ω*((chosenPartnerMatching (word ω)).card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    have hc := Finset.card_filter_add_card_filter_not
      (s := chosenPartnerMatching (word ω)) (valid ω)
    have hr : ((retainedPartnerMatching word valid ω).card : ℝ) +
        ((discardedPartnerMatching word valid ω).card : ℝ) =
        ((chosenPartnerMatching (word ω)).card : ℝ) := by
      exact_mod_cast hc
    rw [← mul_add,hr]
  linarith

end
end Jacobson.Pentagon

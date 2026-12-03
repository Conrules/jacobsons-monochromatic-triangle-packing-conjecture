import Jacobson.EffectiveSupportGreedy

open scoped BigOperators

namespace Jacobson.EffectiveSupport

variable {V : Type*} [Fintype V]

noncomputable def average (f : V → ℝ) : ℝ := (∑ v, f v) / Fintype.card V

theorem average_mono {f g : V → ℝ} (h : ∀ v, f v ≤ g v) : average f ≤ average g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => h v) (Nat.cast_nonneg _)

@[simp] theorem average_zero : average (fun _ : V => (0 : ℝ)) = 0 := by
  simp [average]

theorem average_nonneg {f : V → ℝ} (h : ∀ v, 0 ≤ f v) : 0 ≤ average f := by
  rw [← average_zero (V := V)]
  exact average_mono h

theorem average_add (f g : V → ℝ) :
    average (fun v => f v + g v) = average f + average g := by
  simp only [average, Finset.sum_add_distrib, add_div]

private theorem sum_div_const {I : Type*} [Fintype I] (f : I → ℝ) (d : ℝ) :
    (∑ i, f i)/d = ∑ i, f i/d := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem average_sum {I : Type*} [Fintype I] (f : I → V → ℝ) :
    average (fun v => ∑ i, f i v) = ∑ i, average (f i) := by
  simp only [average, ← sum_div_const]
  rw [Finset.sum_comm]

@[simp] theorem average_one [Nonempty V] : average (fun _ : V => (1 : ℝ)) = 1 := by
  have h := Nat.ne_of_gt (Fintype.card_pos (α := V))
  simp [average, h]

noncomputable def flag (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

theorem flag_nonneg (p : Prop) [Decidable p] : 0 ≤ flag p := by
  unfold flag
  split <;> norm_num

noncomputable def miss (adj : V → V → Bool) (r v : V) : ℝ :=
  flag (adj r v = false)

omit [Fintype V] in
theorem miss_nonneg (adj : V → V → Bool) (r v : V) : 0 ≤ miss adj r v := flag_nonneg _

theorem average_miss (adj : V → V → Bool) (r : V) :
    average (miss adj r) = ((missingNeighbors adj r).card : ℝ) / Fintype.card V := by
  simp only [average, miss, flag, missingNeighbors, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter, apply_ite (Nat.cast : ℕ → ℝ), Nat.cast_one, Nat.cast_zero]

section Labels

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def classMass (lab : V → I) (i : I) : ℝ :=
  average (fun v => flag (lab v = i))

omit [Fintype I] in
theorem classMass_nonneg (lab : V → I) (i : I) : 0 ≤ classMass lab i :=
  average_nonneg fun _ => flag_nonneg _

theorem classMass_mul (lab : V → I) (f : I → ℝ) :
    (∑ i, classMass lab i * f i) = average (fun v => f (lab v)) := by
  simp only [classMass, average, div_mul_eq_mul_div, ← sum_div_const, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp [flag, ite_mul]

@[simp] theorem classMass_sum [Nonempty V] (lab : V → I) : (∑ i, classMass lab i) = 1 := by
  simpa only [mul_one, average_one] using classMass_mul lab (fun _ => 1)

variable (adj : V → V → Bool) (root : I → V) (lab : V → I)

def good (v : V) : Prop := ∀ j, j ≠ lab v → adj (root j) v = true

instance goodDecidable (v : V) : Decidable (good adj root lab v) :=
  inferInstanceAs (Decidable (∀ j, j ≠ lab v → adj (root j) v = true))

noncomputable def goodMass (i : I) : ℝ :=
  average (fun v => flag (lab v = i ∧ good adj root lab v))

noncomputable def badMass : ℝ := average (fun v => flag (¬ good adj root lab v))

noncomputable def rootMiss (i : I) : ℝ := average (miss adj (root i))

theorem goodMass_nonneg (i : I) : 0 ≤ goodMass adj root lab i :=
  average_nonneg fun _ => flag_nonneg _

theorem goodMass_le_classMass (i : I) : goodMass adj root lab i ≤ classMass lab i := by
  apply average_mono
  intro v
  by_cases h : lab v = i <;> by_cases hv : good adj root lab v <;> simp [flag, h, hv]

theorem goodMass_sum [Nonempty V] : (∑ i, goodMass adj root lab i) = 1-badMass adj root lab := by
  have hp (v : V) : (∑ i, flag (lab v = i ∧ good adj root lab v)) +
      flag (¬ good adj root lab v) = 1 := by
    by_cases h : good adj root lab v <;> simp [h, flag]
  have hmean := congrArg average (funext hp)
  rw [average_add, average_sum, average_one] at hmean
  unfold goodMass badMass
  linarith only [hmean]

omit [Fintype I] in
theorem classMass_le_rootMiss
    (hmiss : ∀ v, adj (root (lab v)) v = false) (i : I) :
    classMass lab i ≤ rootMiss adj root i := by
  apply average_mono
  intro v
  by_cases h : lab v = i
  · rw [← h]
    simp [flag, miss, hmiss]
  · simpa only [flag, if_neg h] using miss_nonneg adj (root i) v

theorem badMass_le_rootMiss_sum [Nonempty V] (hmiss : ∀ v, adj (root (lab v)) v = false) :
    badMass adj root lab ≤ (∑ i, rootMiss adj root i)-1 := by
  have hp (v : V) : 1 + flag (¬ good adj root lab v) ≤ ∑ i, miss adj (root i) v := by
    have hx : miss adj (root (lab v)) v = 1 := by simp [miss, flag, hmiss]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (lab v)), hx]
    by_cases h : good adj root lab v
    · simp only [flag, not_true_eq_false, h, if_false, add_zero]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => miss_nonneg adj (root j) v)
    · have hex : ∃ j, j ≠ lab v ∧ adj (root j) v = false := by
        by_contra h'
        apply h
        intro j hj
        cases hval : adj (root j) v with
        | false => exact (h' ⟨j, hj, hval⟩).elim
        | true => rfl
      obtain ⟨j, hj, hfalse⟩ := hex
      have hb : (1 : ℝ) ≤ ∑ i ∈ Finset.univ.erase (lab v), miss adj (root i) v := by
        calc
          1 = miss adj (root j) v := by simp [miss, flag, hfalse]
          _ ≤ _ := Finset.single_le_sum (fun i _ => miss_nonneg adj (root i) v)
            (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
      simp only [flag, if_pos h]
      linarith only [hb]
  have hmean := average_mono hp
  rw [average_add, average_sum, average_one] at hmean
  unfold rootMiss badMass
  linarith only [hmean]

/-- The average root deficit bounds the actual deficit from below because
each root has maximum degree in its candidate set. -/
theorem classMass_rootMiss_le
    (hchosen : ∀ v, (missingNeighbors adj (root (lab v))).card ≤
      (missingNeighbors adj v).card) :
    (∑ i, classMass lab i * rootMiss adj root i) ≤
      average (fun v => average (miss adj v)) := by
  rw [classMass_mul]
  apply average_mono
  intro v
  rw [rootMiss, average_miss, average_miss]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hchosen v)) (Nat.cast_nonneg _)

end Labels

namespace GreedyPartition

variable {adj : V → V → Bool}

def label (P : GreedyPartition adj (Finset.univ : Finset V)) (v : V) : Fin P.size :=
  P.cls ⟨v, Finset.mem_univ v⟩

/-- If the missing-edge mass is less than one fourth and at most five
roots can occur, the actual greedy algorithm chooses exactly five roots. -/
theorem size_eq_five [Nonempty V] (P : GreedyPartition adj (Finset.univ : Finset V))
    (hsize : P.size ≤ 5) (hmass : average (fun v => average (miss adj v)) < 1/4) :
    P.size = 5 := by
  have hsum := classMass_rootMiss_le adj P.root P.label (fun v => P.min_missing ⟨v, Finset.mem_univ v⟩)
  have hle (i : Fin P.size) := classMass_le_rootMiss adj P.root P.label
    (fun v => P.missing ⟨v, Finset.mem_univ v⟩) i
  have hSq : (∑ i, classMass P.label i ^ 2) ≤ average (fun v => average (miss adj v)) := by
    apply le_trans _ hsum
    exact Finset.sum_le_sum fun i _ => by
      simpa only [pow_two] using mul_le_mul_of_nonneg_left (hle i) (classMass_nonneg P.label i)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin P.size))
    (classMass P.label) (fun _ => 1)
  simp only [mul_one, classMass_sum, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
  have hnonneg : 0 ≤ ∑ i, classMass P.label i ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSqBound : (1 : ℝ) ≤ (∑ i, classMass P.label i ^ 2) * P.size := by
    calc
      1 = (1 : ℝ)^2 := by norm_num
      _ ≤ (√(∑ i, classMass P.label i ^ 2)*√(P.size : ℝ))^2 :=
        pow_le_pow_left₀ zero_le_one hcs 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hnonneg, Real.sq_sqrt (Nat.cast_nonneg _)]
  by_contra h
  have hfour : (P.size : ℝ) ≤ 4 := by exact_mod_cast (show P.size ≤ 4 by omega)
  nlinarith only [hSqBound, mul_le_mul_of_nonneg_left hfour hnonneg, hSq, hmass]

end GreedyPartition

#print axioms classMass_mul
#print axioms goodMass_sum
#print axioms badMass_le_rootMiss_sum
#print axioms classMass_rootMiss_le
#print axioms GreedyPartition.size_eq_five

end Jacobson.EffectiveSupport

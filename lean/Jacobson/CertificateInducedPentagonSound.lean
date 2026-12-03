import Jacobson.CertificateInducedPentagonRows
import Jacobson.CertificateInducedPentagonSum
import Jacobson.EffectiveSupportPentagonInducibility
import Jacobson.CertificateHostCatalogue

/-! The unchecked input of the generic implication is just the finite
integer certificate. A common-root Gram row becomes a sum of squares
after taking two independent extensions of the root. -/
namespace Jacobson.Certificate.InducedPentagon

open Flags Relabeling Sampling
open scoped BigOperators

def sampleBits {I V : Type*} [DecidableEq I] (c : V → V → Bool)
    (u : I → V) (i j : I) : Bool :=
  if i = j then false else c (u i) (u j)

private theorem sampleBits_restrict {I J V : Type*} [DecidableEq I] [DecidableEq J]
    (c : V → V → Bool) (u : J → V) (p : I → J) (hp : Function.Injective p) :
    (fun i j => sampleBits c u (p i) (p j)) = sampleBits c (u ∘ p) := by
  funext i j
  simp [sampleBits, hp.eq_iff]

variable {V : Type} [Fintype V]

private def rootSample (s : RootSize) (u : Fin 6 → V) : Fin s.root → V :=
  u ∘ splitHost s ∘ Sum.inl

private def tailSample (s : RootSize) (u : Fin 6 → V) (right : Bool) :
    Fin s.attachment → V :=
  if right then u ∘ splitHost s ∘ Sum.inr ∘ Sum.inr
  else u ∘ splitHost s ∘ Sum.inr ∘ Sum.inl

private def joinSample (s : RootSize) (r : Fin s.root → V) (a : Fin s.attachment → V) :
    Fin (s.root+s.attachment) → V :=
  Sum.elim r a ∘ finSumFinEquiv.symm

private theorem flank_position_eq (s : RootSize) (u : Fin 6 → V) (right : Bool) :
    u ∘ flankPosition s right = joinSample s (rootSample s u) (tailSample s u right) := by
  funext i
  change u (splitHost s (sidePosition s right (finSumFinEquiv.symm i))) =
    Sum.elim (rootSample s u) (tailSample s u right) (finSumFinEquiv.symm i)
  generalize finSumFinEquiv.symm i = j
  cases j <;> cases right <;> rfl

private def Block.accepted (b : Block) (c : V → V → Bool) (r : Fin b.size.root → V) : Bool :=
  decide (encodePairs (orderedPairs b.size.root) (sampleBits c r) = b.rootMask)

private def Block.feature (b : Block) (rank : PackedIntegers) (c : V → V → Bool)
    (r : Fin b.size.root → V) (a : Fin b.size.attachment → V) : Int :=
  rankValue rank (b.index (encodePairs (extensionPairs b.size)
    (sampleBits c (joinSample b.size r a)))).val

private theorem root_code_sample (s : RootSize) (c : V → V → Bool) (u : Fin 6 → V) :
    rootCode s (sampleBits c u) = encodePairs (orderedPairs s.root) (sampleBits c (rootSample s u)) := by
  unfold rootCode
  rw [sampleBits_restrict c u (rootPosition s) (rootPosition_injective s)]
  rfl

private theorem flank_code_sample (s : RootSize) (c : V → V → Bool)
    (u : Fin 6 → V) (right : Bool) :
    flankCode s (sampleBits c u) right = encodePairs (extensionPairs s)
      (sampleBits c (joinSample s (rootSample s u) (tailSample s u right))) := by
  unfold flankCode
  rw [sampleBits_restrict c u (flankPosition s right) (flankPosition_injective s right),
    flank_position_eq]

private theorem block_score_eq (b : Block) (hb : b.checkGram = true)
    (c : V → V → Bool) (u : Fin 6 → V) :
    (b.score (sampleBits c u) : ℝ) =
      (b.ranks.map fun r =>
        if b.accepted c (rootSample b.size u) then
          (b.feature r c (rootSample b.size u) (tailSample b.size u false) : ℝ) *
            (b.feature r c (rootSample b.size u) (tailSample b.size u true) : ℝ)
        else 0).sum := by
  unfold Block.score Block.accepted
  rw [root_code_sample, flank_code_sample b.size c u false, flank_code_sample b.size c u true]
  simp only [decide_eq_true_eq]
  split_ifs with h
  · rw [b.gramEntry_eq hb]
    unfold Block.dot Block.feature
    simp [Int.cast_list_sum, List.map_map, Function.comp_def]
  · simp

private theorem finset_sum_list {X A : Type*} [Fintype X] (values : List A) (f : A → X → ℝ) :
    (∑ x, (values.map fun a => f a x).sum) = (values.map fun a => ∑ x, f a x).sum := by
  induction values with
  | nil => simp
  | cons a rest ih => simp [Finset.sum_add_distrib, ih]

private theorem block_sum_nonneg (b : Block) (hb : b.checkGram = true) (c : V → V → Bool) :
    0 ≤ ∑ u : Fin 6 → V, (b.score (sampleBits c u) : ℝ) := by
  simp_rw [block_score_eq b hb c]
  rw [finset_sum_list]
  apply List.sum_nonneg
  intro v hv
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hv
  exact sum_attachment_product_nonneg (splitHost b.size) (b.accepted c)
    (fun root tail => (b.feature r c root tail : ℝ))

private noncomputable def graphBits (g : SixHosts) (p : SixPermutations) :
    Fin 6 → Fin 6 → Bool := by
  classical
  exact fun i j => decide (g.Adj (p i) (p j))

private theorem graphBits_graphOfMask (m : Nat) (p : SixPermutations) :
    graphBits (graphOfMask m) p = maskBits m p := by
  funext i j
  by_cases hij : i = j
  · subst j
    simp [graphBits, maskBits]
  · have hp : p i ≠ p j := p.injective.ne hij
    simp [graphBits, maskBits, graphOfMask, hij, hp]

private noncomputable def orbitScore (C : Certificate) (g : SixHosts) : Int :=
  ∑ p : SixPermutations, C.score (graphBits g p)

private theorem orbitScore_graphOfMask (C : Certificate) (m : Nat) :
    orbitScore C (graphOfMask m) = C.rowScore m := by
  classical
  simp only [orbitScore, Certificate.rowScore, graphBits_graphOfMask]
  rw [← allPermutations_toFinset, Finset.sum_list_map_count]
  apply Finset.sum_congr rfl
  intro p hp
  simp [List.count_eq_one_of_mem allPermutations_nodup (List.mem_toFinset.mp hp)]

private theorem orbitScore_relabel (C : Certificate) (a : SixHosts) (g : SixPermutations) :
    orbitScore C (relabelHost g a) = orbitScore C a := by
  unfold orbitScore
  apply Fintype.sum_equiv (Equiv.mulLeft g⁻¹)
  intro p
  congr 1

private theorem orbitScore_le (C : Certificate) (catalogue : CompleteHostCatalogue)
    (hRows : C.checkRows catalogue.masks = true) (a : SixHosts) : orbitScore C a ≤ C.upper := by
  obtain ⟨n, hn, he⟩ := graphOfMask_surjective a
  obtain ⟨m, hm, g, hg⟩ := catalogue.covers n hn
  rw [← he, ← hg, orbitScore_relabel, orbitScore_graphOfMask]
  exact C.row_le hRows hm

private def drawnGraph (c : V → V → Bool) (hsym : ∀ x y, c x y = c y x)
    (u : Fin 6 → V) : SixHosts where
  Adj i j := i ≠ j ∧ c (u i) (u j) = true
  symm := ⟨fun i j h => ⟨Ne.symm h.1, by simpa only [hsym (u j) (u i)] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem drawnGraph_bits (c : V → V → Bool) (hsym : ∀ x y, c x y = c y x)
    (u : Fin 6 → V) (p : SixPermutations) :
    graphBits (drawnGraph c hsym u) p = sampleBits c (u ∘ p) := by
  funext i j
  by_cases hij : i = j
  · subst j
    simp [graphBits, sampleBits]
  · simp [graphBits, drawnGraph, sampleBits, hij, p.injective.ne hij]

private theorem summed_scores (C : Certificate) (catalogue : CompleteHostCatalogue)
    (hRows : C.checkRows catalogue.masks = true)
    (c : V → V → Bool) (hsym : ∀ x y, c x y = c y x) :
    720 * (∑ u : Fin 6 → V, (C.score (sampleBits c u) : ℝ)) ≤
      (Fintype.card V : ℝ)^6 * (C.upper : ℝ) := by
  have h (u : Fin 6 → V) :
      (∑ p : SixPermutations, (C.score (sampleBits c (u ∘ p)) : ℝ)) ≤ (C.upper : ℝ) := by
    have hu := orbitScore_le C catalogue hRows (drawnGraph c hsym u)
    have hi : (∑ p : SixPermutations, C.score (sampleBits c (u ∘ p))) ≤ C.upper := by
      simpa only [orbitScore, drawnGraph_bits] using hu
    exact_mod_cast hi
  have hd := Finset.sum_le_sum (s := Finset.univ) (fun u _ => h u)
  have permutation_invariance (p : SixPermutations) :
      (∑ u : Fin 6 → V, (C.score (sampleBits c (u ∘ p)) : ℝ)) =
        ∑ u : Fin 6 → V, (C.score (sampleBits c u) : ℝ) :=
    Fintype.sum_equiv (p.symm.arrowCongr (Equiv.refl V)) _ _ (fun _ => rfl)
  rw [Finset.sum_comm] at hd
  simp_rw [permutation_invariance] at hd
  simpa [Fintype.card_fun,Fintype.card_perm,nsmul_eq_mul, show Nat.factorial 6 = 720 by decide] using hd

private theorem cycle_eq_pattern (color : V → V → Color)
    (hsym : ∀ x y, color x y = color y x) (u : Fin 6 → V) :
    cycleBit (sampleBits (fun x y => FiniteModel.asBool (color x y)) u) = true ↔
      Pentagon.ColorPattern color (fun i => u i.castSucc) := by
  simp only [cycleBit, decide_eq_true_eq, Pentagon.ColorPattern,
    EffectiveSupport.pentagon_pattern_iff_regular
      (fun i j : Fin 5 => FiniteModel.asBool (color (u i.castSucc) (u j.castSucc)))
      (fun i j => congrArg FiniteModel.asBool (hsym _ _))]
  unfold EffectiveSupport.redRegularFive
  have h (i j : Fin 5) :
      (if j=i then (0:ℕ) else if sampleBits (fun x y => FiniteModel.asBool (color x y)) u
        i.castSucc j.castSucc then 1 else 0) =
      if j=i then 0 else if FiniteModel.asBool (color (u i.castSucc) (u j.castSucc)) then 1 else 0 := by
    by_cases e : j = i
    · simp [e]
    · simp [e,sampleBits,(Fin.castSucc_injective _).ne (Ne.symm e)]
  simp only [h]

/-- Upper bound for the with-replacement induced pentagon density. -/
theorem finite_density_le (C : Certificate) (catalogue : CompleteHostCatalogue)
    (hRows : C.checkRows catalogue.masks = true)
    (hGrams : ∀ b ∈ C.blocks, b.checkGram = true)
    [Nonempty V] (color : V → V → Color) (hsym : ∀ x y, color x y = color y x) :
    Pentagon.finiteInducedDensity color ≤ (C.upper : ℝ) / (720 * C.objectiveWeight) := by
  let c (x y : V) := FiniteModel.asBool (color x y)
  have h (u : Fin 6 → V) :
      (C.score (sampleBits c u) : ℝ) =
        (C.objectiveWeight : ℝ) * Pentagon.patternIndicator color (fun i => u i.castSucc) +
          (C.blocks.map fun b => (b.score (sampleBits c u) : ℝ)).sum := by
    classical
    simp only [Certificate.score, Int.cast_add, Int.cast_list_sum, List.map_map, Function.comp_apply]
    rw [show ((if cycleBit (sampleBits c u) then (C.objectiveWeight : Int) else 0 : Int) : ℝ) =
      (C.objectiveWeight : ℝ) * Pentagon.patternIndicator color (fun i => u i.castSucc) by
        have he := cycle_eq_pattern color hsym u
        change cycleBit (sampleBits c u) = true ↔ _ at he
        unfold Pentagon.patternIndicator
        by_cases hp : Pentagon.ColorPattern color (fun i => u i.castSucc)
        · simp [hp,he.mpr hp]
        · have hq : cycleBit (sampleBits c u) ≠ true := fun ht => hp (he.mp ht)
          simp [hp,hq]]
    rfl
  have hnonneg : 0 ≤ (C.blocks.map fun b =>
      ∑ u : Fin 6 → V, (b.score (sampleBits c u) : ℝ)).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    exact block_sum_nonneg b (hGrams b hb) c
  have hsum : (C.objectiveWeight : ℝ) * ((Fintype.card V : ℝ) *
      ∑ a : Fin 5 → V, Pentagon.patternIndicator color a) ≤
      ∑ u : Fin 6 → V, (C.score (sampleBits c u) : ℝ) := by
    simp_rw [h]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_ignore_last, finset_sum_list]
    exact le_add_of_nonneg_right hnonneg
  have hN : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hW : 0 < (C.objectiveWeight : ℝ) := by exact_mod_cast C.objective_positive
  change (∑ a : Fin 5 → V, Pentagon.patternIndicator color a)/(Fintype.card V : ℝ)^5 ≤ _
  apply (div_le_div_iff₀ (pow_pos hN _) (mul_pos (by norm_num) hW)).mpr
  refine le_of_mul_le_mul_left ?_ hN
  calc
    _ = 720 * ((C.objectiveWeight : ℝ) * ((Fintype.card V : ℝ) *
      ∑ a : Fin 5 → V, Pentagon.patternIndicator color a)) := by ring
    _ ≤ 720 * (∑ u : Fin 6 → V, (C.score (sampleBits c u) : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by
      simpa only [pow_succ (Fintype.card V : ℝ) 5, mul_comm, mul_left_comm] using
        summed_scores C catalogue hRows c (fun x y => congrArg FiniteModel.asBool (hsym x y))

#print axioms finite_density_le

end Jacobson.Certificate.InducedPentagon

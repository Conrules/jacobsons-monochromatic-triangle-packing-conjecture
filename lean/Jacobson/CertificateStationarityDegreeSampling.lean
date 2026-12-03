import Jacobson.CertificateStationarityDegreeEvaluation
import Jacobson.CertificateFiniteLabelledEdges
import Jacobson.EffectiveSupportPentagonObjective

/-! The fixed-position degree tests use the first five or four vertices as
roots. The remaining vertices are independent attachments. -/
namespace Jacobson.Certificate.Stationarity.Degree

open Flags RootNumerics Sampling StationaryDegree MomentLimit FlagSampling FiniteModel MeasureTheory
open EffectiveSupport.Sampling
open scoped BigOperators

private theorem sampleMass_snoc (S : Example) {n : Nat} (root : Fin n → S.V) (x : S.V) :
    sampleMass S (Fin.snoc root x) = sampleMass S root * S.model.vertexMass x := by
  simp only [sampleMass, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- Split a finite sample into its initial coordinates and one last draw. -/
theorem expect_snoc (S : Example) {n : Nat} (f : (Fin (n+1) → S.V) → ℝ) :
    expect (sampleMass S) f =
      expect (sampleMass (I := Fin n) S) (fun root =>
        expect S.model.vertexMass (fun x => f (Fin.snoc root x))) := by
  classical
  unfold expect
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => S.V))]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro root _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change sampleMass S (Fin.snoc root x) * f (Fin.snoc root x) =
    sampleMass S root * (S.model.vertexMass x * f (Fin.snoc root x))
  rw [sampleMass_snoc, mul_assoc]

theorem expect_snoc_pair (S : Example) {n : Nat} (f : (Fin (n+2) → S.V) → ℝ) :
    expect (sampleMass S) f =
      expect (sampleMass (I := Fin n) S) (fun root =>
        expect (productWeight S.model.vertexMass S.model.vertexMass) (fun p =>
          f (Fin.snoc (Fin.snoc root p.1) p.2))) := by
  rw [expect_snoc (n := n+1), expect_snoc (n := n)]
  simp only [expect, productWeight, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

private theorem expect_mul_left {A : Type} [Fintype A] (μ : A → ℝ) (a : ℝ) (f : A → ℝ) :
    expect μ (fun x => a * f x) = a * expect μ f := by
  unfold expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring

private theorem degree_expect_add {A : Type} [Fintype A] (μ : A → ℝ) (f g : A → ℝ) :
    expect μ (fun x => f x + g x) = expect μ f + expect μ g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

private theorem sampleMass_nonnegative (S : Example) {n : Nat} (root : Fin n → S.V) :
    0 ≤ sampleMass S root :=
  Finset.prod_nonneg fun i _ => S.model.vertexMass_nonneg (root i)

private theorem vertexMass_positive (S : Example) {n : Nat} (root : Fin n → S.V)
    (positive : 0 < sampleMass S root) (i : Fin n) : 0 < S.model.vertexMass (root i) := by
  by_contra missing
  have zero : S.model.vertexMass (root i) = 0 :=
    le_antisymm (le_of_not_gt missing) (S.model.vertexMass_nonneg _)
  have h : sampleMass S root = 0 := by
    unfold sampleMass
    exact Finset.prod_eq_zero (Finset.mem_univ i) zero
  rw [h] at positive
  exact lt_irrefl 0 positive

private def firstEndpoint (e : Nat) : Fin 6 := Fin.ofNat 6 Cost.edgePairs[e]!.1
private def secondEndpoint (e : Nat) : Fin 6 := Fin.ofNat 6 Cost.edgePairs[e]!.2

private theorem endpoint_slots : ∀ e : Fin 15,
    firstVertex e.val = vertexSlot (firstEndpoint e.val) ∧
    secondVertex e.val = vertexSlot (secondEndpoint e.val) := by decide +kernel

def vertexDraw {V : Type} (u : Slot → V) : Fin 6 → V := fun i => u (vertexSlot i)

def drawColor {V : Type} [Fintype V] (M : FiniteModel V) (draw : Fin 6 → V) (e : Nat) : Bool :=
  asBool (M.color (draw (firstEndpoint e)) (draw (secondEndpoint e)))

noncomputable def drawWeight {V : Type} [Fintype V]
    (M : FiniteModel V) (draw : Fin 6 → V) (e : Nat) : ℝ :=
  M.weight (draw (firstEndpoint e)) (draw (secondEndpoint e))

def drawMask {V : Type} [Fintype V] (M : FiniteModel V) (draw : Fin 6 → V) : Nat :=
  encodeBits ((List.range 15).map (drawColor M draw))

private theorem drawMask_bit {V : Type} [Fintype V] (M : FiniteModel V) (draw : Fin 6 → V)
    (e : Nat) (valid : e < 15) : (drawMask M draw).testBit e = drawColor M draw e := by
  unfold drawMask
  rw [encodeBits_testBit _ _ (by simpa using valid)]
  simp

private theorem sampled_mask {V : Type} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (M : FiniteModel V) (u : Slot → V) :
    hostMask M.sampler u = drawMask M (vertexDraw u) := by
  unfold hostMask drawMask
  apply congrArg encodeBits
  apply List.map_congr_left
  intro e member
  have valid := List.mem_range.mp member
  obtain ⟨first, second⟩ := endpoint_slots ⟨e, valid⟩
  change asBool (M.color (u (firstVertex e)) (u (secondVertex e))) =
    asBool (M.color (u (vertexSlot (firstEndpoint e))) (u (vertexSlot (secondEndpoint e))))
  rw [first, second]

private theorem sampled_weight {V : Type} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (M : FiniteModel V) (u : Slot → V) (e : Nat)
    (valid : e < 15) : coordinateWeight M.sampler u e = drawWeight M (vertexDraw u) e := by
  rw [coordinateWeight_valid _ _ valid]
  obtain ⟨first, second⟩ := endpoint_slots ⟨e, valid⟩
  change M.weight (u (firstVertex e)) (u (secondVertex e)) =
    M.weight (u (vertexSlot (firstEndpoint e))) (u (vertexSlot (secondEndpoint e)))
  rw [first, second]

theorem labelledTest_finite_value {V : Type} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (M : FiniteModel V) (data : Tables) (u : Slot → V) :
    labelledTest M.sampler (labelled data) u =
      polynomialValue (drawWeight M (vertexDraw u)) (labelled data (drawMask M (vertexDraw u))) := by
  unfold labelledTest
  rw [sampled_mask]
  apply polynomialValue_agree_on
  intro term member e edge
  exact sampled_weight M u e (labelled_legal data _ term member e edge)

theorem labelledTest_expect (S : Example) [MeasurableSpace S.V] [MeasurableSingletonClass S.V]
    (data : Tables) :
    (∫ u, labelledTest S.model.sampler (labelled data) u ∂seedLaw S.model.seedMeasure Slot) =
      expect (sampleMass (I := Fin 6) S) (fun draw =>
        polynomialValue (drawWeight S.model draw) (labelled data (drawMask S.model draw))) := by
  simp_rw [labelledTest_finite_value]
  let f (draw : Fin 6 → S.V) :=
    polynomialValue (drawWeight S.model draw) (labelled data (drawMask S.model draw))
  change (∫ u : Slot → S.V, f (fun i => u (Fin.castAdd 15 i)) ∂seedLaw S.model.seedMeasure Slot) =
    expect (sampleMass (I := Fin 6) S) f
  calc
    _ = ∫ draw, f draw ∂seedLaw S.model.seedMeasure (Fin 6) :=
      integral_selected_coordinates S.model.seedMeasure (Fin.castAdd 15 : Fin 6 → Slot)
        (Fin.castAdd_injective 6 15) f (measurable_of_countable _)
    _ = expect (sampleMass (I := Fin 6) S) f := integral_finite_seed_sample S f

private theorem maskBy_agree {f g : Nat → Bool} (positions : List Nat)
    (agree : ∀ e ∈ positions, f e = g e) : maskBy f positions = maskBy g positions := by
  unfold maskBy
  have fold (pairs : List (Nat × Nat)) (start : Nat)
      (hp : ∀ pair ∈ pairs, f pair.1 = g pair.1) :
      pairs.foldl (fun s pair => s + if f pair.1 then 2^pair.2 else 0) start =
        pairs.foldl (fun s pair => s + if g pair.1 then 2^pair.2 else 0) start := by
    induction pairs generalizing start with
    | nil => rfl
    | cons head tail ih =>
      simp only [List.foldl_cons, hp head (List.mem_cons_self ..)]
      exact ih _ fun pair mem => hp pair (List.mem_cons_of_mem _ mem)
  apply fold
  rw [List.forall_mem_zipIdx']
  exact fun i hi => agree positions[i] (List.getElem_mem hi)

private def withinPrefix (n e : Nat) : Prop :=
  e < 15 ∧ (firstEndpoint e).val < n ∧ (secondEndpoint e).val < n

private instance (n e : Nat) : Decidable (withinPrefix n e) := by unfold withinPrefix; infer_instance

private theorem rootFive_within (e : Nat) (member : e ∈ rootFiveEdges) : withinPrefix 5 e := by
  have all : rootFiveEdges.all (fun e => decide (withinPrefix 5 e)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all e member)

private theorem rootFour_within (e : Nat) (member : e ∈ rootFourEdges) : withinPrefix 4 e := by
  have all : rootFourEdges.all (fun e => decide (withinPrefix 4 e)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all e member)

private theorem draw_word_agree {V : Type} [Fintype V] (M : FiniteModel V)
    (n : Nat) (positions : List Nat) (valid : ∀ e ∈ positions, withinPrefix n e)
    (a b : Fin 6 → V) (agree : ∀ i : Fin 6, i.val < n → a i = b i) :
    extract (drawMask M a) positions = extract (drawMask M b) positions := by
  change Cost.extractMask (drawMask M a) positions = Cost.extractMask (drawMask M b) positions
  simp only [extractMask_eq_maskBy]
  apply maskBy_agree
  intro e member
  obtain ⟨bound, first, second⟩ := valid e member
  rw [drawMask_bit M a e bound, drawMask_bit M b e bound]
  simp only [drawColor, agree _ first, agree _ second]

private theorem snoc_agree {V : Type} {n k : Nat} (bound : k ≤ n)
    (a b : Fin n → V) (x y : V) (agree : ∀ i : Fin n, i.val < k → a i = b i)
    (i : Fin (n+1)) (hi : i.val < k) :
    (Fin.snoc a x : Fin (n+1) → V) i = (Fin.snoc b y : Fin (n+1) → V) i := by
  let j : Fin n := ⟨i.val, lt_of_lt_of_le hi bound⟩
  have cast : j.castSucc = i := Fin.ext rfl
  rw [← cast]
  simpa only [Fin.snoc_castSucc] using agree j hi

noncomputable def linearRootTest {V : Type} [Fintype V] (data : Tables) (M : FiniteModel V)
    (upper : Bool) (draw : Fin 6 → V) : ℝ :=
  let tests := linearTests data (drawMask M draw)
  markedWeight (if upper then tests.2 else tests.1) (drawWeight M draw)

private theorem linear_test_nonnegative {V : Type} [Fintype V] (data : Tables) (M : FiniteModel V)
    (upper : Bool) (draw : Fin 6 → V) : 0 ≤ linearRootTest data M upper draw := by
  unfold linearRootTest
  apply markedWeight_nonneg
  intro e _
  exact ⟨M.weight_nonneg _ _, M.weight_le_one _ _⟩

private theorem linear_test_agree {V : Type} [Fintype V] (data : Tables) (M : FiniteModel V)
    (upper : Bool) (a b : Fin 6 → V) (agree : ∀ i : Fin 6, i.val < 5 → a i = b i) :
    linearRootTest data M upper a = linearRootTest data M upper b := by
  have tests : linearTests data (drawMask M a) = linearTests data (drawMask M b) := by
    unfold linearTests
    rw [draw_word_agree M 5 rootFiveEdges rootFive_within a b agree]
  unfold linearRootTest
  rw [tests]
  apply markedWeight_congr
  intro e member
  obtain ⟨_, first, second⟩ := rootFive_within e member
  unfold drawWeight
  simp only [agree _ first, agree _ second]

noncomputable def linearTerm {V : Type} [Fintype V] (data : Tables)
    (M : FiniteModel V) (upper : Bool) (draw : Fin 6 → V) : ℝ :=
  (if upper then (1000000 : ℝ) else 2500000) * linearRootTest data M upper draw *
    (if upper then M.weight (draw 0) (draw 5) - certificateUpper
      else certificateLower - M.weight (draw 0) (draw 5))

theorem linear_expect_nonpositive (S : Example) (data : Tables) (upper : Bool)
    (hRows : ∀ x, 0 < S.model.vertexMass x →
      CertificateRows (S.model.rowFee .red x) (S.model.rowFee .blue x)) :
    expect (sampleMass (I := Fin 6) S) (linearTerm data S.model upper) ≤ 0 := by
  rw [expect_snoc (n := 5)]
  let test (root : Fin 5 → S.V) : ℝ :=
    (if upper then (1000000 : ℝ) else 2500000) *
      linearRootTest data S.model upper (Fin.snoc root (root 0))
  have hTest (root : Fin 5 → S.V) : 0 ≤ test root := by
    apply mul_nonneg
    · cases upper <;> norm_num
    · exact linear_test_nonnegative _ _ _ _
  have score (root : Fin 5 → S.V) (x : S.V) :
      linearTerm data S.model upper (Fin.snoc root x) = test root *
        (if upper then S.model.weight (root 0) x - certificateUpper
          else certificateLower - S.model.weight (root 0) x) := by
    have roots := linear_test_agree data S.model upper (Fin.snoc root x)
      (Fin.snoc root (root 0)) (snoc_agree le_rfl _ _ _ _ (fun _ _ => rfl))
    have first : (Fin.snoc root x : Fin 6 → S.V) 0 = root 0 := by
      change (Fin.snoc root x : Fin 6 → S.V) (0 : Fin 5).castSucc = root 0
      simp only [Fin.snoc_castSucc]
    have last : (Fin.snoc root x : Fin 6 → S.V) 5 = x := by
      change (Fin.snoc root x : Fin 6 → S.V) (Fin.last 5) = x
      simp only [Fin.snoc_last]
    simp only [linearTerm, test, roots, first, last]
  simp only [score, expect_mul_left]
  exact linear_degree_test_nonpositive S.model
    (fun root : Fin 5 → S.V => root 0) (sampleMass S) test upper
    (sampleMass_nonnegative S) hTest
    (fun root positive => hRows (root 0) (vertexMass_positive S root positive 0))

noncomputable def quadraticRootTest {V : Type} [Fintype V] (data : Tables) (M : FiniteModel V)
    (signed : Bool) (draw : Fin 6 → V) : ℝ :=
  let tests := quadraticTests data (drawMask M draw)
  if signed then (tests.2 : ℝ) else (tests.1 : ℝ)

private theorem quadratic_test_nonnegative {V : Type} [Fintype V] (data : Tables) (M : FiniteModel V)
    (signed : Bool) (draw : Fin 6 → V) : 0 ≤ quadraticRootTest data M signed draw := by
  cases signed <;> simp [quadraticRootTest]

private theorem quadratic_test_agree {V : Type} [Fintype V] (data : Tables) (M : FiniteModel V)
    (signed : Bool) (a b : Fin 6 → V) (agree : ∀ i : Fin 6, i.val < 4 → a i = b i) :
    quadraticRootTest data M signed a = quadraticRootTest data M signed b := by
  have tests : quadraticTests data (drawMask M a) = quadraticTests data (drawMask M b) := by
    unfold quadraticTests
    rw [draw_word_agree M 4 rootFourEdges rootFour_within a b agree]
  unfold quadraticRootTest
  rw [tests]

noncomputable def quadraticTerm {V : Type} [Fintype V] (data : Tables)
    (M : FiniteModel V) (signed : Bool) (draw : Fin 6 → V) : ℝ :=
  (if signed then (2000000000000 : ℝ) else 5000000000000) *
    quadraticRootTest data M signed draw *
    (if signed then signedAttachment M (draw 0) (draw 4) (draw 5)
      else spreadAttachment M (draw 0) (draw 4) (draw 5))

private def attachPair {V : Type} (root : Fin 4 → V) (p : V × V) : Fin 6 → V :=
  Fin.snoc (Fin.snoc root p.1) p.2

private theorem attachPair_zero {V : Type} (root : Fin 4 → V) (p : V × V) :
    attachPair root p 0 = root 0 := by
  change (Fin.snoc (Fin.snoc root p.1 : Fin 5 → V) p.2 : Fin 6 → V)
    ((0 : Fin 4).castSucc.castSucc) = root 0
  simp only [Fin.snoc_castSucc]

private theorem attachPair_four {V : Type} (root : Fin 4 → V) (p : V × V) :
    attachPair root p 4 = p.1 := by
  change (Fin.snoc (Fin.snoc root p.1 : Fin 5 → V) p.2 : Fin 6 → V) (Fin.last 4).castSucc = p.1
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private theorem attachPair_five {V : Type} (root : Fin 4 → V) (p : V × V) :
    attachPair root p 5 = p.2 := Fin.snoc_last _ _

private theorem attachPair_agree {V : Type} (root : Fin 4 → V) (p q : V × V) :
    ∀ i : Fin 6, i.val < 4 → attachPair root p i = attachPair root q i :=
  snoc_agree (by decide : 4 ≤ 5) _ _ _ _
    (snoc_agree (by decide : 4 ≤ 4) _ _ _ _ (fun _ _ => rfl))

theorem quadratic_expect_nonpositive (S : Example) (data : Tables) (signed : Bool)
    (hRows : ∀ x, 0 < S.model.vertexMass x →
      CertificateRows (S.model.rowFee .red x) (S.model.rowFee .blue x)) :
    expect (sampleMass (I := Fin 6) S) (quadraticTerm data S.model signed) ≤ 0 := by
  rw [expect_snoc_pair (n := 4)]
  let test (root : Fin 4 → S.V) : ℝ :=
    (if signed then (2000000000000 : ℝ) else 5000000000000) *
      quadraticRootTest data S.model signed (attachPair root (root 0, root 0))
  have hTest (root : Fin 4 → S.V) : 0 ≤ test root := by
    apply mul_nonneg
    · cases signed <;> norm_num
    · exact quadratic_test_nonnegative _ _ _ _
  have score (root : Fin 4 → S.V) (p : S.V × S.V) :
      quadraticTerm data S.model signed (attachPair root p) = test root *
        (if signed then signedAttachment S.model (root 0) p.1 p.2
          else spreadAttachment S.model (root 0) p.1 p.2) := by
    have roots := quadratic_test_agree data S.model signed (attachPair root p)
      (attachPair root (root 0, root 0)) (attachPair_agree root p _)
    simp only [quadraticTerm, test, roots, attachPair_zero, attachPair_four, attachPair_five]
  change expect (sampleMass (I := Fin 4) S) (fun root =>
    expect (productWeight S.model.vertexMass S.model.vertexMass) (fun p =>
      quadraticTerm data S.model signed (attachPair root p))) ≤ 0
  simp only [score, expect_mul_left]
  exact quadratic_degree_test_nonpositive S.model
    (fun root : Fin 4 → S.V => root 0) (sampleMass S) test signed
    (sampleMass_nonnegative S) hTest
    (fun root positive => hRows (root 0) (vertexMass_positive S root positive 0))

private theorem draw_weight_three {V : Type} [Fintype V] (M : FiniteModel V) (draw : Fin 6 → V) :
    drawWeight M draw 3 = M.weight (draw 0) (draw 4) := rfl

private theorem draw_weight_four {V : Type} [Fintype V] (M : FiniteModel V) (draw : Fin 6 → V) :
    drawWeight M draw 4 = M.weight (draw 0) (draw 5) := rfl

private theorem draw_signed_attachment {V : Type} [Fintype V] (M : FiniteModel V)
    (draw : Fin 6 → V) :
    signedSlack ((drawMask M draw).testBit 3 == (drawMask M draw).testBit 4)
      (M.weight (draw 0) (draw 4)) (M.weight (draw 0) (draw 5)) =
        signedAttachment M (draw 0) (draw 4) (draw 5) := by
  rw [drawMask_bit M draw 3 (by decide), drawMask_bit M draw 4 (by decide)]
  change signedSlack (asBool (M.color (draw 0) (draw 4)) == asBool (M.color (draw 0) (draw 5)))
      (M.weight (draw 0) (draw 4)) (M.weight (draw 0) (draw 5)) =
    signedAttachment M (draw 0) (draw 4) (draw 5)
  cases h₁ : M.color (draw 0) (draw 4) <;> cases h₂ : M.color (draw 0) (draw 5) <;>
    simp [signedSlack, signedAttachment, asBool, h₁, h₂]

theorem labelled_draw_value {V : Type} [Fintype V] (data : Tables) (M : FiniteModel V)
    (draw : Fin 6 → V) :
    polynomialValue (drawWeight M draw) (labelled data (drawMask M draw)) =
      linearTerm data M false draw + linearTerm data M true draw +
        quadraticTerm data M false draw + quadraticTerm data M true draw := by
  rw [labelled_value, draw_weight_three, draw_weight_four, draw_signed_attachment]
  rfl

theorem labelled_integral_nonpositive (S : Example) [MeasurableSpace S.V] [MeasurableSingletonClass S.V]
    (data : Tables)
    (hRows : ∀ x, 0 < S.model.vertexMass x →
      CertificateRows (S.model.rowFee .red x) (S.model.rowFee .blue x)) :
    (∫ u, labelledTest S.model.sampler (labelled data) u ∂seedLaw S.model.seedMeasure Slot) ≤ 0 := by
  rw [labelledTest_expect]
  simp_rw [labelled_draw_value, degree_expect_add]
  exact add_nonpos (add_nonpos (add_nonpos
    (linear_expect_nonpositive S data false hRows)
    (linear_expect_nonpositive S data true hRows))
    (quadratic_expect_nonpositive S data false hRows))
    (quadratic_expect_nonpositive S data true hRows)

#print axioms expect_snoc_pair
#print axioms labelled_integral_nonpositive

end Jacobson.Certificate.Stationarity.Degree

import Jacobson.CertificateCost
import Jacobson.MeasuredFlagSampling
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Bits
import Mathlib.Data.List.Enum

/-! Realizations of the disjoint four-vertex test and the extra fee edge.
The 21 slots are six vertex draws followed by one draw per unordered pair. -/

namespace Jacobson.Certificate.Sampling

open Jacobson.Certificate.Cost
open Jacobson.MeasuredFlagSampling
open MeasureTheory

abbrev Slot := Fin 21
abbrev EdgeSlot := Fin 15
abbrev TestSlot := Fin 18
abbrev FeeSlot := Fin 3

def firstVertex (e : Nat) : Slot := Fin.ofNat _ edgePairs[e]!.1
def secondVertex (e : Nat) : Slot := Fin.ofNat _ edgePairs[e]!.2
def edgeNoise (e : Nat) : Slot := Fin.ofNat _ (6 + e)

def feeSlots (e : EdgeSlot) (i : FeeSlot) : Slot :=
  [firstVertex e.val, secondVertex e.val, edgeNoise e.val][i.val]!

def spareSlots (e : EdgeSlot) : List Slot :=
  ((List.range 21).map (Fin.ofNat _)).filter fun v =>
    v != firstVertex e.val && v != secondVertex e.val && v != edgeNoise e.val

def coordinateMap (e : EdgeSlot) : TestSlot ⊕ FeeSlot → Slot
  | .inl i => (spareSlots e)[i.val]!
  | .inr i => feeSlots e i

set_option maxRecDepth 20000 in
theorem coordinates_bijective : ∀ e : EdgeSlot, Function.Bijective (coordinateMap e) := by
  decide

noncomputable def coordinates (e : EdgeSlot) : TestSlot ⊕ FeeSlot ≃ Slot :=
  Equiv.ofBijective (coordinateMap e) (coordinates_bijective e)

def testIndex (e : EdgeSlot) (s : Slot) : TestSlot :=
  (spareSlots e).idxOf s |> Fin.ofNat _

def testUses (e : EdgeSlot) (p : EdgeSlot) : Prop :=
  p.val ∈ outsidePositions e.val

instance (e p : EdgeSlot) : Decidable (testUses e p) :=
  inferInstanceAs (Decidable (p.val ∈ outsidePositions e.val))

set_option maxRecDepth 20000 in
theorem test_slots_correct : ∀ e p : EdgeSlot, testUses e p →
    coordinateMap e (.inl (testIndex e (firstVertex p.val))) = firstVertex p.val ∧
    coordinateMap e (.inl (testIndex e (secondVertex p.val))) = secondVertex p.val ∧
    coordinateMap e (.inl (testIndex e (edgeNoise p.val))) = edgeNoise p.val := by
  decide

theorem outsidePositions_lt {e p : Nat} (hp : p ∈ outsidePositions e) : p < 15 :=
  List.mem_range.mp (List.mem_filter.mp hp).1

/-- Only the vertex and edge seed draws are assumed independent. The colors
and weights of edges may be arbitrary measurable functions of their draws. -/
structure DecoratedSampler (Ω : Type*) [MeasurableSpace Ω] where
  color : Ω × Ω × Ω → Bool
  weight : Ω × Ω × Ω → ℝ
  measurable_color : Measurable color
  measurable_weight : Measurable weight
  bounded_weight : ∀ x, 0 ≤ weight x ∧ weight x ≤ 1

variable {Ω : Type*} [MeasurableSpace Ω]

def fullSeed (u : Slot → Ω) (p : Nat) : Ω × Ω × Ω :=
  (u (firstVertex p), u (secondVertex p), u (edgeNoise p))

def testSeed (e : EdgeSlot) (v : TestSlot → Ω) (p : Nat) : Ω × Ω × Ω :=
  (v (testIndex e (firstVertex p)), v (testIndex e (secondVertex p)),
   v (testIndex e (edgeNoise p)))

def feeSeed (v : FeeSlot → Ω) : Ω × Ω × Ω := (v 0, v 1, v 2)

def edgeFee (K : DecoratedSampler Ω) (c : Bool) (v : FeeSlot → Ω) : ℝ :=
  if K.color (feeSeed v) = c then K.weight (feeSeed v) else 0

omit [MeasurableSpace Ω] in
private theorem testSeed_split (e : EdgeSlot) (u : Slot → Ω) {p : Nat}
    (hp : p ∈ outsidePositions e.val) :
    testSeed e (fun i => u (coordinates e (.inl i))) p = fullSeed u p := by
  let q : EdgeSlot := ⟨p, outsidePositions_lt hp⟩
  obtain ⟨h₁, h₂, h₃⟩ := test_slots_correct e q hp
  simp only [testSeed, fullSeed]
  change (u (coordinateMap e (.inl (testIndex e (firstVertex p)))),
      u (coordinateMap e (.inl (testIndex e (secondVertex p)))),
      u (coordinateMap e (.inl (testIndex e (edgeNoise p))))) = _
  rw [h₁, h₂, h₃]

omit [MeasurableSpace Ω] in
private theorem feeSeed_split (e : EdgeSlot) (u : Slot → Ω) :
    feeSeed (fun i => u (coordinates e (.inr i))) = fullSeed u e.val := by
  rfl

def encodeBits (bits : List Bool) : Nat :=
  bits.foldr Nat.bit 0

theorem encodeBits_testBit (bits : List Bool) (p : Nat) (hp : p < bits.length) :
    (encodeBits bits).testBit p = bits[p] := by
  induction bits generalizing p with
  | nil => simp at hp
  | cons b bits ih =>
      cases p with
      | zero => simp [encodeBits]
      | succ p =>
          simpa [encodeBits, Nat.testBit_bit_succ] using ih p (by simpa using hp)

def hostMask (K : DecoratedSampler Ω) (u : Slot → Ω) : Nat :=
  encodeBits ((List.range 15).map fun p => K.color (fullSeed u p))

theorem hostMask_testBit (K : DecoratedSampler Ω) (u : Slot → Ω)
    {p : Nat} (hp : p < 15) :
    (hostMask K u).testBit p = K.color (fullSeed u p) := by
  unfold hostMask
  rw [encodeBits_testBit _ _ (by simpa using hp)]
  simp

def maskBy (bits : Nat → Bool) (positions : List Nat) : Nat :=
  positions.zipIdx.foldl (fun s (j, i) => s + if bits j then 2 ^ i else 0) 0

theorem extractMask_eq_maskBy (mask : Nat) (positions : List Nat) :
    extractMask mask positions = maskBy mask.testBit positions := rfl

private theorem maskBy_congr {f g : Nat → Bool} (positions : List Nat)
    (h : ∀ p ∈ positions, f p = g p) :
    maskBy f positions = maskBy g positions := by
  unfold maskBy
  have helper (xs : List (Nat × Nat)) (init : Nat)
      (hx : ∀ x ∈ xs, f x.1 = g x.1) :
      xs.foldl (fun s x => s + if f x.1 then 2 ^ x.2 else 0) init =
      xs.foldl (fun s x => s + if g x.1 then 2 ^ x.2 else 0) init := by
    induction xs generalizing init with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.foldl_cons, hx x (List.mem_cons_self ..)]
        exact ih _ fun a ha => hx a (List.mem_cons_of_mem _ ha)
  apply helper
  rw [List.forall_mem_zipIdx']
  exact fun i hi => h positions[i] (List.getElem_mem hi)

def sampleTest (K : DecoratedSampler Ω) (table : Lookup) (coeff : TestCoefficients)
    (e : EdgeSlot) (c : Bool) (v : TestSlot → Ω) : ℝ :=
  let positions := outsidePositions e.val
  let mask := maskBy (fun p => K.color (testSeed e v p)) positions
  polynomialValue (fun p => K.weight (testSeed e v p))
    (testPolynomial table coeff mask positions c)

private theorem testPolynomial_value_congr {x y : Nat → ℝ}
    (table : Lookup) (coeff : TestCoefficients) (m : Nat) (positions : List Nat) (c : Bool)
    (h : ∀ p ∈ positions, x p = y p) :
    polynomialValue x (testPolynomial table coeff m positions c) =
    polynomialValue y (testPolynomial table coeff m positions c) := by
  unfold testPolynomial polynomialValue
  simp only [List.map_cons, List.sum_cons, monomialValue, List.map_nil, List.prod_nil,
    List.map_map]
  congr 2
  apply List.map_congr_left
  rw [List.forall_mem_zipIdx']
  intro i hi
  simp [h positions[i] (List.getElem_mem hi)]

theorem edge_polynomial_sample_factor (K : DecoratedSampler Ω) (table : Lookup)
    (coeff : TestCoefficients) (num den : Int) (u : Slot → Ω) (e : EdgeSlot) :
    let left := fun i : TestSlot => u (coordinates e (.inl i))
    let right := fun i : FeeSlot => u (coordinates e (.inr i))
    polynomialValue (fun p => K.weight (fullSeed u p))
      (edgePolynomial table coeff num den (hostMask K u) e.val) =
      sampleTest K table coeff e false left *
        ((den : ℝ) * edgeFee K false right - (num : ℝ)) +
      sampleTest K table coeff e true left *
        ((den : ℝ) * edgeFee K true right - (num : ℝ)) := by
  dsimp only
  have hm : extractMask (hostMask K u) (outsidePositions e.val) =
      maskBy (fun p => K.color (testSeed e (fun i => u (coordinates e (.inl i))) p))
        (outsidePositions e.val) := by
    rw [extractMask_eq_maskBy]
    refine maskBy_congr _ fun p hp => ?_
    rw [hostMask_testBit K u (outsidePositions_lt hp), testSeed_split e u hp]
  have ht (c : Bool) :
      polynomialValue (fun p => K.weight (fullSeed u p))
        (testPolynomial table coeff (extractMask (hostMask K u) (outsidePositions e.val))
          (outsidePositions e.val) c) =
      sampleTest K table coeff e c (fun i => u (coordinates e (.inl i))) := by
    unfold sampleTest
    rw [hm]
    exact testPolynomial_value_congr table coeff _ _ c fun p hp =>
      congrArg K.weight (testSeed_split e u hp).symm
  unfold edgePolynomial
  simp only [polynomialValue_append, polynomialValue_mul, ht, fee_value]
  rw [hostMask_testBit K u e.isLt]
  simp only [edgeFee, feeSeed_split]

end Jacobson.Certificate.Sampling

namespace Jacobson.Certificate.Sampling

open Jacobson.Certificate.Cost
open Jacobson.MeasuredFlagSampling
open MeasureTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Bounded measurable real tests are closed under sums and products. -/
private def BoundedTest {X : Type*} [MeasurableSpace X] (f : X → ℝ) : Prop :=
  Measurable f ∧ ∃ b : ℝ, 0 ≤ b ∧ ∀ x, |f x| ≤ b

private theorem BoundedTest.constant {X : Type*} [MeasurableSpace X] (a : ℝ) :
    BoundedTest (fun _ : X => a) :=
  ⟨measurable_const, |a|, abs_nonneg a, fun _ => le_rfl⟩

private theorem BoundedTest.add {X : Type*} [MeasurableSpace X] {f g : X → ℝ}
    (hf : BoundedTest f) (hg : BoundedTest g) :
    BoundedTest (fun x => f x + g x) := by
  obtain ⟨hf, F, hF, hFb⟩ := hf
  obtain ⟨hg, G, hG, hGb⟩ := hg
  exact ⟨hf.add hg, F + G, add_nonneg hF hG,
    fun x => (abs_add_le _ _).trans (add_le_add (hFb x) (hGb x))⟩

private theorem BoundedTest.mul {X : Type*} [MeasurableSpace X] {f g : X → ℝ}
    (hf : BoundedTest f) (hg : BoundedTest g) :
    BoundedTest (fun x => f x * g x) := by
  obtain ⟨hf, F, hF, hFb⟩ := hf
  obtain ⟨hg, G, hG, hGb⟩ := hg
  refine ⟨hf.mul hg, F * G, mul_nonneg hF hG, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hFb x) (hGb x) (abs_nonneg _) hF

private theorem BoundedTest.integrable {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (hf : BoundedTest f) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨hm, b, _, hb⟩ := hf
  apply Integrable.of_bound hm.aestronglyMeasurable b
  exact Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x

private theorem BoundedTest.comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : Y → ℝ} {g : X → Y} (hf : BoundedTest f) (hg : Measurable g) :
    BoundedTest (f ∘ g) := by
  obtain ⟨hm, b, hb₀, hb⟩ := hf
  exact ⟨hm.comp hg, b, hb₀, fun x => hb (g x)⟩

private theorem measurable_feeSeed : Measurable (feeSeed : (FeeSlot → Ω) → Ω × Ω × Ω) :=
  (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))

private theorem measurable_testSeed (e : EdgeSlot) (p : Nat) :
    Measurable (fun v : TestSlot → Ω => testSeed e v p) :=
  (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk (measurable_pi_apply _))

private theorem edgeFee_bounded (K : DecoratedSampler Ω) (c : Bool) :
    BoundedTest (edgeFee K c) := by
  have hc := K.measurable_color.comp (measurable_feeSeed (Ω := Ω))
  refine ⟨?_, 1, zero_le_one, fun v => ?_⟩
  · exact Measurable.ite (hc (measurableSet_singleton c))
      (K.measurable_weight.comp measurable_feeSeed) measurable_const
  · unfold edgeFee
    split
    · have hb := K.bounded_weight (feeSeed v)
      simpa only [abs_of_nonneg hb.1] using hb.2
    · simp

private theorem measurable_maskBy {X : Type*} [MeasurableSpace X] (b : Nat → X → Bool)
    (hb : ∀ p, Measurable (b p)) (positions : List Nat) :
    Measurable (fun x => maskBy (fun p => b p x) positions) := by
  unfold maskBy
  have meas (ps : List (Nat × Nat)) (init : X → ℕ) (hi : Measurable init) :
      Measurable (fun x =>
        ps.foldl (fun s (j, i) => s + if b j x then 2 ^ i else 0) (init x)) := by
    induction ps generalizing init with
    | nil => exact hi
    | cons a rest ih =>
        simp only [List.foldl_cons]
        apply ih
        have iteMeas : Measurable (fun x => if b a.1 x then 2 ^ a.2 else (0 : Nat)) :=
          Measurable.ite ((hb a.1) (measurableSet_singleton true)) measurable_const measurable_const
        exact hi.add iteMeas
  exact meas _ _ measurable_const

private theorem testPolynomial_eval (table : Lookup) (coeff : TestCoefficients)
    (m : Nat) (positions : List Nat) (c : Bool) (w : Nat → ℝ) :
    polynomialValue w (testPolynomial table coeff m positions c) =
      (coeff (table.plain m) c : ℝ) + (positions.zipIdx.map fun (p, i) =>
        (coeff (table.withMark m i) c : ℝ) * w p).sum := by
  simp [testPolynomial, polynomialValue, monomialValue, Function.comp_def]

private theorem sampleTest_bounded (K : DecoratedSampler Ω) (table : Lookup)
    (coeff : TestCoefficients) (e : EdgeSlot) (c : Bool)
    (hc : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |(coeff i c : ℝ)| ≤ C) :
    BoundedTest (sampleTest K table coeff e c) := by
  let ms (v : TestSlot → Ω) := maskBy (fun p => K.color (testSeed e v p)) (outsidePositions e.val)
  have hm : Measurable ms := measurable_maskBy _ (fun p =>
    K.measurable_color.comp (measurable_testSeed e p)) _
  obtain ⟨C, hC, hc⟩ := hc
  have hb (f : Nat → Nat) : BoundedTest (fun v : TestSlot → Ω => (coeff (f (ms v)) c : ℝ)) :=
    ⟨(measurable_of_countable (fun m => (coeff (f m) c : ℝ))).comp hm,
      C, hC, fun _ => hc _⟩
  have hw (p : Nat) : BoundedTest (fun v : TestSlot → Ω => K.weight (testSeed e v p)) := by
    refine ⟨K.measurable_weight.comp (measurable_testSeed e p), 1, zero_le_one, ?_⟩
    intro v
    have hb' := K.bounded_weight (testSeed e v p)
    simpa only [abs_of_nonneg hb'.1] using hb'.2
  have hsum (xs : List (Nat × Nat)) :
      BoundedTest (fun v : TestSlot → Ω => (xs.map fun (p, i) =>
        (coeff (table.withMark (ms v) i) c : ℝ) * K.weight (testSeed e v p)).sum) := by
    induction xs with
    | nil => exact BoundedTest.constant 0
    | cons a xs ih =>
        exact ((hb fun m => table.withMark m a.2).mul (hw a.1)).add ih
  unfold sampleTest
  simp_rw [testPolynomial_eval]
  exact (hb table.plain).add (hsum _)

private theorem integral_add_bounded {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f g : X → ℝ}
    (hf : BoundedTest f) (hg : BoundedTest g) :
    (∫ x, (f x + g x) ∂μ) = (∫ x, f x ∂μ) + ∫ x, g x ∂μ := by
  simpa only [Pi.add_apply] using integral_add (hf.integrable μ) (hg.integrable μ)

private noncomputable def sampleProduct (K : DecoratedSampler Ω) (table : Lookup)
    (coeff : TestCoefficients) (num den : Int) (e : EdgeSlot) (c : Bool) (u : Slot → Ω) : ℝ :=
    sampleTest K table coeff e c (fun i => u (coordinates e (.inl i))) *
      ((den : ℝ) * edgeFee K c (fun i => u (coordinates e (.inr i))) - (num : ℝ))

private theorem sampleProduct_bounded (K : DecoratedSampler Ω) (table : Lookup)
    (coeff : TestCoefficients) (num den : Int) (e : EdgeSlot) (c : Bool)
    (hCoeff : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |(coeff i c : ℝ)| ≤ C) :
    BoundedTest (sampleProduct K table coeff num den e c) := by
    have hleft : Measurable (fun u : Slot → Ω => fun i : TestSlot =>
        u (coordinates e (.inl i))) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    have hright : Measurable (fun u : Slot → Ω => fun i : FeeSlot =>
        u (coordinates e (.inr i))) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    have hf := (edgeFee_bounded K c).comp hright
    have ht := (sampleTest_bounded K table coeff e c hCoeff).comp hleft
    have hg := (BoundedTest.constant (den : ℝ)).mul hf
    have hall := ht.mul (hg.add (BoundedTest.constant (-(num : ℝ))))
    change BoundedTest (fun u => _ * (_ - _))
    simpa only [Function.comp_apply, sub_eq_add_neg] using hall

def edgeValue (K : DecoratedSampler Ω) (table : Lookup) (coeff : TestCoefficients)
    (num den : Int) (e : Nat) (u : Slot → Ω) : ℝ :=
  polynomialValue (fun p => K.weight (fullSeed u p))
    (edgePolynomial table coeff num den (hostMask K u) e)

private theorem edgeValue_bounded (K : DecoratedSampler Ω) (table : Lookup)
    (coeff : TestCoefficients) (num den : Int) (e : EdgeSlot)
    (hCoeff : ∀ c, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |(coeff i c : ℝ)| ≤ C) :
    BoundedTest (edgeValue K table coeff num den e.val) := by
  have he : edgeValue K table coeff num den e.val = fun u =>
      sampleProduct K table coeff num den e false u +
      sampleProduct K table coeff num den e true u :=
    funext fun u => edge_polynomial_sample_factor K table coeff num den u e
  rw [he]
  exact (sampleProduct_bounded K table coeff num den e false (hCoeff false)).add
    (sampleProduct_bounded K table coeff num den e true (hCoeff true))

/-- The actual product sampling law makes every centered disjoint-edge summand
of this certificate vanish, using the same two color fees. -/
theorem edge_polynomial_integral_zero (K : DecoratedSampler Ω) (table : Lookup)
    (coeff : TestCoefficients) (num den : Int) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (e : EdgeSlot)
    (hCoeff : ∀ c, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |(coeff i c : ℝ)| ≤ C)
    (hFee : ∀ c, (den : ℝ) *
        (∫ v, edgeFee K c v ∂(Measure.pi fun _ : FeeSlot => μ)) = (num : ℝ)) :
    (∫ u, edgeValue K table coeff num den e.val u ∂(Measure.pi fun _ : Slot => μ)) = 0 := by
  let prod := sampleProduct K table coeff num den e
  have integrableCase (c : Bool) : BoundedTest (prod c) :=
    sampleProduct_bounded K table coeff num den e c (hCoeff c)
  have hzero (c : Bool) :
      (∫ u, prod c u ∂(Measure.pi fun _ : Slot => μ)) = 0 :=
    centered_fee_disjoint_coordinates (coordinates e) μ (sampleTest K table coeff e c)
      (edgeFee K c) num den ((edgeFee_bounded K c).integrable _) (hFee c)
  have hpoint (u : Slot → Ω) :
      edgeValue K table coeff num den e.val u =
      prod false u + prod true u := edge_polynomial_sample_factor K table coeff num den u e
  simp_rw [hpoint]
  rw [integral_add_bounded _ (integrableCase false) (integrableCase true),
    hzero false, hzero true, zero_add]

/-- Sum the certificate's fifteen centered fee edges, retaining one fixed sampler
for both colors and all choices of the disjoint four-set. -/
theorem host_polynomial_integral_zero (K : DecoratedSampler Ω) (table : Lookup)
    (coeff : TestCoefficients) (num den : Int) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hCoeff : ∀ c, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |(coeff i c : ℝ)| ≤ C)
    (hFee : ∀ c, (den : ℝ) *
        (∫ v, edgeFee K c v ∂(Measure.pi fun _ : FeeSlot => μ)) = (num : ℝ)) :
    (∫ u, polynomialValue (fun p => K.weight (fullSeed u p))
      (hostPolynomial table coeff num den (hostMask K u))
      ∂(Measure.pi fun _ : Slot => μ)) = 0 := by
  let ν := Measure.pi fun _ : Slot => μ
  let val (es : List Nat) (u : Slot → Ω) :=
    polynomialValue (fun p => K.weight (fullSeed u p))
      (es.flatMap (edgePolynomial table coeff num den (hostMask K u)))
  have partialSum (es : List Nat) (he : ∀ e ∈ es, e < 15) :
      BoundedTest (val es) ∧ (∫ u, val es u ∂ν) = 0 := by
    induction es with
    | nil =>
        exact ⟨BoundedTest.constant 0, by simp [val, polynomialValue]⟩
    | cons e es ih =>
        let idx : EdgeSlot := ⟨e, he e (List.mem_cons_self ..)⟩
        have hh := edgeValue_bounded K table coeff num den idx hCoeff
        obtain ⟨hb, hz⟩ := ih fun i hi => he i (List.mem_cons_of_mem _ hi)
        have hp : val (e :: es) = fun u => edgeValue K table coeff num den e u + val es u := by
          funext u
          exact polynomialValue_append ..
        rw [hp]
        refine ⟨hh.add hb, ?_⟩
        rw [integral_add_bounded ν hh hb, hz]
        simpa only [add_zero] using
          edge_polynomial_integral_zero K table coeff num den μ idx hCoeff hFee
  exact (partialSum (List.range 15) fun _ he => List.mem_range.mp he).2

end Jacobson.Certificate.Sampling

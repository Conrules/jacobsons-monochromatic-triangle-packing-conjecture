import Jacobson.CertificateUniversalVarianceObjective

/-! The global quadratic row at source index 88286. At the balanced
fees its integral is a nonpositive multiple of the variance defect. -/
namespace Jacobson.Certificate.UniversalVariance

open Orbits Local Sampling MeasureTheory Relabeling Projected
open scoped BigOperators Sym2

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

def turanMultiplier : ℤ :=
  43259360229580449349010566659285087963586028236320150709227088732908471731932197027843750

private def turanCoefficient : Monomial → ℤ
  | [] => 15
  | [_] => -20
  | [i,j] => if i = j then 15 else 0
  | _ => 0

def turanRowWith (m : ℤ) (mask : ℕ) : RawHost :=
  ⟨mask, false, quadraticMonomials.map (fun term => m*turanCoefficient term)⟩

def turanRow (mask : ℕ) : RawHost := turanRowWith turanMultiplier mask

private def turanTerms (e : EdgeSlot) : SparsePolynomial :=
  [([],turanMultiplier),([e.val],-20*turanMultiplier),([e.val,e.val],15*turanMultiplier)]

private def turanPolynomial : SparsePolynomial :=
  (List.ofFn turanTerms).flatten

private theorem turan_match (mask : ℕ) :
    matchesFast (rawHostPolynomial (turanRow mask)) turanPolynomial = true := by
  change matchesFast (rawHostPolynomial (turanRow 0)) turanPolynomial = true
  decide

private def edgeScore (w : ℝ) : ℝ := 1-20*w+15*w^2

private theorem turanPolynomial_value (w : ℕ → ℝ) :
    polynomialValue w turanPolynomial = (turanMultiplier:ℝ) * ∑ e : EdgeSlot, edgeScore (w e.val) := by
  have flattenValue (L : List SparsePolynomial) :
      polynomialValue w L.flatten = (L.map (polynomialValue w)).sum := by
    induction L with
    | nil => rfl
    | cons hd tl ih => simp [polynomialValue_append,ih]
  simp only [turanPolynomial,flattenValue,List.map_ofFn,List.sum_ofFn,Function.comp_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [turanTerms, polynomialValue_cons, polynomialValue_nil, monomialValue,
    List.map_nil,List.prod_nil,List.map_cons,List.prod_cons,Int.cast_mul,Int.cast_neg,
    Int.cast_ofNat,mul_one,add_zero,edgeScore]
  ring

private def turanScore {Ω : Type*} [MeasurableSpace Ω] (K : DecoratedSampler Ω)
    (u : Slot → Ω) : ℝ := ∑ e : EdgeSlot, edgeScore (K.weight (fullSeed u e.val))

private theorem turanScore_invariant {Ω : Type*} [MeasurableSpace Ω]
    {K : DecoratedSampler Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ}
    (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (g : SixPermutations) :
    (fun u => turanScore K (permuteDraw g u)) =ᵐ[Measure.pi fun _ : Slot => μ]
      turanScore K := by
  filter_upwards [sampled_permutation h g] with u hu
  have hw (e : EdgeSlot) :
      K.weight (fullSeed (permuteDraw g u) e.val) = K.weight (fullSeed u (edgePerm g e).val) := by
    rw [← coordinateWeight_valid _ _ e.isLt, ← coordinateWeight_valid _ _ (edgePerm g e).isLt]
    exact (hu.2 (edgeAt e.val)).trans (by rw [coordinateWeight,edgePerm_map])
  unfold turanScore
  simp only [hw]
  exact Equiv.sum_comp (edgePerm g) (fun e : EdgeSlot => edgeScore (K.weight (fullSeed u e.val)))

private theorem scoreIntegral_scale {Ω : Type*} [MeasurableSpace Ω]
    (K : DecoratedSampler Ω) (μ : Measure Ω) (a : SixHosts) (d : ℝ) (test : (Slot → Ω) → ℝ) :
    scoreIntegral K μ a (fun u => d*test u) = d*scoreIntegral K μ a test := by
  unfold scoreIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    unfold onHostScore
    split <;> simp_all

noncomputable local instance turanClassType : Fintype HostClass := Fintype.ofFinite _

private theorem integral_turanScore {V : Type} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (M : FiniteModel V)
    (hFees : ∀ c, M.fee c = 1/10) :
    (∫ u : Slot → V, turanScore M.sampler u ∂(Measure.pi fun _ : Slot => M.seedMeasure)) =
      -(225:ℝ)*M.weightVariance := by
  let K := M.sampler
  let μ := M.seedMeasure
  have hwt (v : FeeSlot → V) :
      K.weight (feeSeed v) = edgeFee K false v + edgeFee K true v := by
    cases hc : K.color (feeSeed v) <;> simp [edgeFee,hc]
  have hMean :
      (∫ v : FeeSlot → V, K.weight (feeSeed v) ∂(Measure.pi fun _ : FeeSlot => μ)) = 1/5 := by
    simp_rw [hwt]
    rw [integral_add .of_finite .of_finite]
    change (∫ v, edgeFee M.sampler false v ∂_) +
      (∫ v, edgeFee M.sampler true v ∂_) = _
    rw [M.sampler_edge_fee false,M.sampler_edge_fee true]
    change M.fee .red + M.fee .blue = _
    rw [hFees .red,hFees .blue]
    norm_num
  have hScore :
      (∫ v : FeeSlot → V, edgeScore (K.weight (feeSeed v))
        ∂(Measure.pi fun _ : FeeSlot => μ)) = -15*M.weightVariance := by
    have hx (x : ℝ) : edgeScore x = 1-5*x-15*defect x := by unfold edgeScore defect; ring
    simp_rw [hx]
    rw [integral_sub .of_finite .of_finite, integral_sub .of_finite .of_finite,
      integral_const, integral_const_mul, integral_const_mul, hMean]
    have hVar : (∫ v, defect (K.weight (feeSeed v)) ∂(Measure.pi fun _ : FeeSlot => μ))
        = M.weightVariance := finite_sampler_variance M
    rw [hVar]
    simp [Measure.real]
  have hEdge (e : EdgeSlot) :
      (∫ u : Slot → V, edgeScore (K.weight (fullSeed u e.val))
        ∂(Measure.pi fun _ : Slot => μ)) = -15*M.weightVariance :=
    (integrate_fullSeed μ e (fun t => edgeScore (K.weight t)) (measurable_of_countable _)).trans hScore
  unfold turanScore
  rw [integral_finsetSum _ (fun _ _ => .of_finite)]
  change (∑ e : EdgeSlot, ∫ u : Slot → V, edgeScore (K.weight (fullSeed u e.val))
    ∂(Measure.pi fun _ : Slot => μ)) = _
  simp [hEdge,nsmul_eq_mul]
  ring

theorem actual_turan_value {V : Type} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (M : FiniteModel V)
    (hFees : ∀ c, M.fee c = 1/10) :
    let v := coordinateMoment (classMoment M.sampler M.seedMeasure)
    ((UniversalLower.hostCatalogue.masks.map turanRow).map fun r => r.rawValue v).sum =
      -(225:ℝ)*(turanMultiplier:ℝ)*M.weightVariance := by
  let v := coordinateMoment (classMoment M.sampler M.seedMeasure)
  let f (m : ℕ) := evaluateHostPolynomial v m turanPolynomial
  have hRaw (m : ℕ) : (turanRow m).rawValue v = f m := by
    rw [rawValue_eq_polynomial]
    exact evaluate_classMoment_eq_of_eval _ _ _
      (fun w => polynomialValue_eq_of_matchesFast w (turan_match m))
  change ((UniversalLower.hostCatalogue.masks.map turanRow).map fun r => r.rawValue v).sum = _
  simp only [List.map_map, Function.comp_def, hRaw]
  rw [UniversalLower.hostCatalogue.sum_representatives]
  let rep := fun a => graphOfMask (UniversalLower.hostCatalogue.representativeMask a)
  let K := M.sampler
  let μ := M.seedMeasure
  have ho := invariant_score_orbit_sum M.sampler_feasible rep UniversalLower.hostCatalogue.rep_valid
    (turanScore K) .of_finite (turanScore_invariant M.sampler_feasible)
  have hs := Cost.UniversalLower.swap_feasible M.sampler_feasible
  have hoS := invariant_score_orbit_sum hs rep UniversalLower.hostCatalogue.rep_valid
    (turanScore K.swap) .of_finite (turanScore_invariant hs)
  have hr (a : HostClass) :
      f (UniversalLower.hostCatalogue.representativeMask a) =
        (turanMultiplier:ℝ) * (((orbitCard (rep a):ℝ) *
          scoreIntegral K μ (rep a) (turanScore K) +
          (orbitCard (rep a):ℝ) * scoreIntegral K.swap μ (rep a) (turanScore K.swap))/2) := by
    unfold f v
    rw [evaluate_classMoment]
    simp_rw [turanPolynomial_value,coordinateWeight_valid _ _ (Fin.isLt _)]
    rw [show (fun u => (turanMultiplier:ℝ) * ∑ e : EdgeSlot, edgeScore
        (K.weight (fullSeed u e.val))) = (fun u => (turanMultiplier:ℝ)*turanScore K u) from rfl,
      show (fun u => (turanMultiplier:ℝ) * ∑ e : EdgeSlot, edgeScore
        (K.swap.weight (fullSeed u e.val))) = (fun u => (turanMultiplier:ℝ)*turanScore K.swap u) from rfl,
      scoreIntegral_scale, scoreIntegral_scale]
    change (orbitCard (rep a):ℝ) * (((turanMultiplier:ℝ)*scoreIntegral K μ (rep a) (turanScore K) +
      (turanMultiplier:ℝ)*scoreIntegral K.swap μ (rep a) (turanScore K.swap))/2) = _
    ring
  simp only [hr,← Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib]
  have hBase : (∑ x, (orbitCard (rep x) : ℝ) * scoreIntegral K μ (rep x) (turanScore K)) =
      -(225:ℝ)*M.weightVariance := ho.trans (integral_turanScore M hFees)
  have hSwapIntegral :
      (∫ u : Slot → V, turanScore K.swap u ∂(Measure.pi fun _ : Slot => μ)) =
        -(225:ℝ)*M.weightVariance := integral_turanScore M hFees
  have hSwap : (∑ x, (orbitCard (rep x) : ℝ) *
      scoreIntegral K.swap μ (rep x) (turanScore K.swap)) =
      -(225:ℝ)*M.weightVariance := hoS.trans hSwapIntegral
  rw [hBase,hSwap]
  ring

private theorem finite_variance_nonnegative {V : Type} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (M : FiniteModel V) :
    0 ≤ M.weightVariance := by
  rw [← finite_sampler_variance M]
  apply integral_nonneg
  intro v
  have hw := M.sampler.bounded_weight (feeSeed v)
  exact mul_nonneg hw.1 (sub_nonneg.mpr hw.2)

theorem actual_turan_nonpositive {V : Type} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (M : FiniteModel V)
    (hFees : ∀ c, M.fee c = 1/10) :
    let v := coordinateMoment (classMoment M.sampler M.seedMeasure)
    ((UniversalLower.hostCatalogue.masks.map turanRow).map fun r => r.rawValue v).sum ≤ 0 := by
  dsimp only
  rw [actual_turan_value M hFees]
  have hVarNonneg := finite_variance_nonnegative M
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num [turanMultiplier]) hVarNonneg

#print axioms actual_turan_value


private theorem zip_mapped {α β : Type} (f : α → β) (L : List α) :
    L.zip (L.map f) = L.map (fun i => (i,f i)) := by
  induction L with
  | nil => rfl
  | cons hd tl ih => simp [ih]

private theorem turanRow_scale (value : MomentFunction) (m : ℤ) (mask : ℕ) :
    (turanRowWith m mask).rawValue value =
      (m:ℝ)*(turanRowWith 1 mask).rawValue value := by
  simp only [rawValue_eq_polynomial,rawHostPolynomial,turanRowWith,RawHost.basis,
    Bool.false_eq_true,if_false,zip_mapped,evaluateHostPolynomial,List.map_map,Function.comp_def,
    Int.cast_mul,one_mul,mul_assoc]
  rw [List.sum_map_mul_left]

private theorem turan_sum_scale (value : MomentFunction) (m : ℤ) :
    ((UniversalLower.hostCatalogue.masks.map (turanRowWith m)).map fun r =>
      r.rawValue value).sum =
      (m:ℝ)*((UniversalLower.hostCatalogue.masks.map (turanRowWith 1)).map fun r =>
        r.rawValue value).sum := by
  simp only [List.map_map,Function.comp_def]
  have hMap : (UniversalLower.hostCatalogue.masks.map fun mask =>
      (turanRowWith m mask).rawValue value) =
        UniversalLower.hostCatalogue.masks.map (fun mask =>
          (m:ℝ)*(turanRowWith 1 mask).rawValue value) :=
    List.map_congr_left (fun mask _ => turanRow_scale value m mask)
  rw [hMap,List.sum_map_mul_left]

/-- All integer rescalings of the global quadratic row have the same
balanced-fee interpretation. -/
theorem actual_turan_value_with {V : Type} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (M : FiniteModel V)
    (hFees : ∀ c, M.fee c = 1/10) (m : ℤ) :
    let v := coordinateMoment (classMoment M.sampler M.seedMeasure)
    ((UniversalLower.hostCatalogue.masks.map (turanRowWith m)).map fun r => r.rawValue v).sum =
      -(225:ℝ)*(m:ℝ)*M.weightVariance := by
  dsimp only
  let v := coordinateMoment (classMoment M.sampler M.seedMeasure)
  let u := ((UniversalLower.hostCatalogue.masks.map (turanRowWith 1)).map fun r => r.rawValue v).sum
  have base : ((UniversalLower.hostCatalogue.masks.map (turanRowWith turanMultiplier)).map
      fun r => r.rawValue v).sum =
      -(225:ℝ)*(turanMultiplier:ℝ)*M.weightVariance := actual_turan_value M hFees
  rw [turan_sum_scale] at base
  have hUnit : u = -(225:ℝ)*M.weightVariance := by
    apply mul_left_cancel₀ (by norm_num [turanMultiplier] : (turanMultiplier:ℝ) ≠ 0)
    exact base.trans (by ring)
  rw [turan_sum_scale]
  change (m:ℝ)*u = _
  rw [hUnit]
  ring

theorem actual_turan_nonpositive_with {V : Type} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (M : FiniteModel V)
    (hFees : ∀ c, M.fee c = 1/10) (m : ℤ) (hm : 0 ≤ m) :
    let v := coordinateMoment (classMoment M.sampler M.seedMeasure)
    ((UniversalLower.hostCatalogue.masks.map (turanRowWith m)).map fun r => r.rawValue v).sum ≤ 0 := by
  dsimp only
  rw [actual_turan_value_with M hFees m]
  have hVarNonneg := finite_variance_nonnegative M
  have hmReal : (0:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hmReal) hVarNonneg

#print axioms actual_turan_value_with

end Jacobson.Certificate.UniversalVariance

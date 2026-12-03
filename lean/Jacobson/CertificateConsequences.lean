import Jacobson.CertificateLightPentagon
import Jacobson.CertificatePentagonDensity
import Jacobson.CertificateUniversalLower
import Jacobson.CertificateUniversalVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Jacobson.Certificate

theorem evaluateGroups_exact_floor (groups : List OrbitGroup) (mass : Nat → Real)
    (moment : Nat → Nat → Real) (floor : Int)
    (hfloor : (groups.map OrbitGroup.residual).min? = some floor)
    (hmass : ∀ i, 0 ≤ mass i)
    (hbox : ∀ i j, 0 ≤ moment i j ∧ moment i j ≤ mass i) :
    (floor : Real) * sumMass groups mass ≤ evaluateGroups groups mass moment := by
  refine evaluateGroups_floor groups mass moment floor ?_ hmass hbox
  apply List.all_eq_true.mpr
  intro group member
  exact decide_eq_true
    ((List.min?_eq_some_iff.mp hfloor).2 _ (List.mem_map_of_mem member))

namespace UniversalLower

/-- Strictly positive residuals rule out a zero-objective expansion whose
constraint rows are nonpositive. The expansion identity is an input. -/
theorem no_zero_expansion (mass : Nat → Real) (moment : Nat → Nat → Real) (slack : Real)
    (hmass : ∀ i, 0 ≤ mass i)
    (hbox : ∀ i j, 0 ≤ moment i j ∧ moment i j ≤ mass i)
    (positiveMass : 0 < sumMass groups mass)
    (expansion : evaluateGroups groups mass moment = slack) (hslack : slack ≤ 0) : False := by
  have positive :=
    objective_positive groups mass moment 0 slack groups_checked hmass hbox positiveMass
      (by simpa only [zero_add] using expansion) hslack
  exact (lt_irrefl 0) positive

end UniversalLower

namespace UniversalVariance

/-- The universal certificate bounds the variance when the asserted
objective identity holds and the constraint contributions are nonpositive. -/
theorem variance_lt_of_expansion (mass : Nat → Real) (moment : Nat → Nat → Real)
    (variance slack : Real)
    (hmass : ∀ i, 0 ≤ mass i)
    (hbox : ∀ i j, 0 ≤ moment i j ∧ moment i j ≤ mass i)
    (positiveMass : 0 < sumMass groups mass)
    (expansion : evaluateGroups groups mass moment =
      (objectiveScale : Real) * ((3297 : Real) / 1000000 - variance) + slack)
    (hslack : slack ≤ 0) : variance < (3297 : Real) / 1000000 := by
  have positive := objective_positive groups mass moment _ slack groups_checked hmass hbox
    positiveMass expansion hslack
  have scalePositive : 0 < (objectiveScale : Real) := by norm_num [objectiveScale]
  exact sub_pos.mp (pos_of_mul_pos_right positive scalePositive.le)

end UniversalVariance

namespace PentagonDensity

private def densityNumerator : Int := 64691410664802397
private def densityDenominator : Int := 1999915293368512266
private def scale : Int := 6 * densityNumerator
private def shift : Int := pentagonFloor * densityDenominator

private def affineResiduals : List Int :=
  List.zipWith (fun r n => scale * r + shift * n) residuals pentagonCounts

private theorem affineResiduals_checked :
    affineResiduals.all (fun a => decide (scale * pentagonFloor ≤ a)) = true := by
  decide

private theorem affineResiduals_length : affineResiduals.length = groups.length := by
  decide

private theorem counts_length : residuals.length = pentagonCounts.length := by decide

private theorem affineResiduals_lower (mass : Nat → Real) (hmass : ∀ i, 0 ≤ mass i) :
    ((scale * pentagonFloor : Int) : Real) * sumMass groups mass ≤
      (scale : Real) * evaluateResiduals residuals mass +
        (shift : Real) * evaluateResiduals pentagonCounts mass := by
  have hForall :
      List.Forall₂ (· ≤ ·) (List.replicate groups.length (scale * pentagonFloor))
        affineResiduals := by
    apply List.forall₂_iff_zip.mpr
    refine ⟨by simpa only [List.length_replicate] using affineResiduals_length.symm, ?_⟩
    intro a b hab
    obtain ⟨ha, hb⟩ := List.of_mem_zip hab
    have aeq := List.eq_of_mem_replicate ha
    rw [aeq]
    exact of_decide_eq_true (List.all_eq_true.mp affineResiduals_checked b hb)
  have hCompare := evaluateResiduals_le _ _ mass hmass hForall
  rw [evaluateResiduals_replicate, affineResiduals,
    evaluateResiduals_zipWith residuals pentagonCounts counts_length] at hCompare
  exact hCompare

/-- With the source normalization, a color-exchange orbit carries half its
total host mass, and the count-weighted sum is three times the probability
of a pentagon on a sampled five-subset. The expansion hypothesis supplies
the nonpositive combined rows from the original certificate. -/
theorem density_ge_of_expansion (mass : Nat → Real) (moment : Nat → Nat → Real)
    (density slack : Real)
    (hmass : ∀ i, 0 ≤ mass i)
    (hbox : ∀ i j, 0 ≤ moment i j ∧ moment i j ≤ mass i)
    (halfMass : sumMass groups mass = (1 : Real) / 2)
    (counted : evaluateResiduals pentagonCounts mass = 3 * density)
    (expansion : evaluateGroups groups mass moment = slack) (hslack : slack ≤ 0) :
    (64691410664802397 : Real) / 1999915293368512266 ≤ density := by
  have hle := evaluateGroups_residuals groups mass moment hbox
  rw [groups_residuals, expansion] at hle
  have haffine := affineResiduals_lower mass hmass
  rw [halfMass, counted] at haffine
  have hscale : (0 : Real) ≤ (scale : Real) := by norm_num [scale, densityNumerator]
  have hnext := mul_nonpos_of_nonneg_of_nonpos hscale (hle.trans hslack)
  norm_num [scale, shift, densityNumerator, densityDenominator, pentagonFloor] at haffine hnext
  linarith

end PentagonDensity

namespace LightPentagon

theorem score_ge_of_expansion (mass : Nat → Real) (moment : Nat → Nat → Real)
    (score slack : Real)
    (hmass : ∀ i, 0 ≤ mass i)
    (hbox : ∀ i j, 0 ≤ moment i j ∧ moment i j ≤ mass i)
    (halfMass : sumMass groups mass = (1 : Real) / 2)
    (expansion : evaluateGroups groups mass moment = (objectiveScale : Real) * score + slack)
    (hslack : slack ≤ 0) :
    (2184949338239110349 : Real) / 120000000000000000000 ≤ score := by
  have hfloor : (groups.map OrbitGroup.residual).min? = some minimumResidual := by
    rw [groups_residuals]
    exact residuals_extrema.1
  have h := evaluateGroups_exact_floor groups mass moment minimumResidual hfloor hmass hbox
  rw [halfMass, expansion] at h
  norm_num [minimumResidual, objectiveScale] at h
  linarith

/-- The weight factor vanishes on hosts that are not pentagons. -/
noncomputable def scoreFactor (pentagon : Bool) (totalWeight : Real) : Real :=
  if pentagon then 1 - totalWeight / 10 else 0

noncomputable def scoreAt (threshold : Real) (pentagon : Bool) (totalWeight : Real) : Real :=
  scoreFactor pentagon totalWeight * (1 - totalWeight / threshold)

theorem scoreFactor_box (pentagon : Bool) (totalWeight : Real)
    (hzero : 0 ≤ totalWeight) (hten : totalWeight ≤ 10) :
    0 ≤ scoreFactor pentagon totalWeight ∧ scoreFactor pentagon totalWeight ≤ 1 := by
  cases pentagon with
  | false => simp [scoreFactor]
  | true =>
    simp only [scoreFactor, ↓reduceIte]
    constructor <;> linarith

theorem scoreAt_le_indicator (threshold : Real) (pentagon : Bool) (totalWeight : Real)
    (hthreshold : 0 < threshold) (hzero : 0 ≤ totalWeight) (hten : totalWeight ≤ 10) :
    scoreAt threshold pentagon totalWeight ≤
      if pentagon = true ∧ totalWeight < threshold then 1 else 0 := by
  have hbox := scoreFactor_box pentagon totalWeight hzero hten
  cases pentagon with
  | false => simp [scoreAt, scoreFactor]
  | true =>
    by_cases h : totalWeight < threshold
    · simp only [true_and, if_pos h, scoreAt]
      have hdivide : 0 ≤ totalWeight / threshold := div_nonneg hzero hthreshold.le
      calc
        _ ≤ scoreFactor true totalWeight * 1 :=
          mul_le_mul_of_nonneg_left (sub_le_self _ hdivide) hbox.1
        _ ≤ 1 := by simpa only [mul_one] using hbox.2
    · simp only [true_and, if_neg h, scoreAt]
      exact mul_nonpos_of_nonneg_of_nonpos hbox.1
        (sub_nonpos.mpr ((le_div_iff₀ hthreshold).2 (by simpa using le_of_not_gt h)))

theorem scoreAt_53_identity (pentagon : Bool) (totalWeight : Real) :
    scoreAt ((53 : Real) / 1000) pentagon totalWeight =
      ((100 : Real) / 53) * scoreAt ((1 : Real) / 10) pentagon totalWeight +
        (-(47 : Real) / 53) * scoreFactor pentagon totalWeight := by
  unfold scoreAt
  ring

/-- The sharper threshold follows after passing the linear pointwise
identity to expectations and applying the induced pentagon density bound. -/
theorem score_53_positive (mean100 meanFactor mean53 : Real)
    (hscore : (2184949338239110349 : Real) / 120000000000000000000 ≤ mean100)
    (hfactor : meanFactor ≤ (1 : Real) / 26)
    (hidentity : mean53 = ((100 : Real) / 53) * mean100 +
      (-(47 : Real) / 53) * meanFactor) :
    (204341397108434537 : Real) / 826800000000000000000 ≤ mean53 ∧ 0 < mean53 := by
  constructor <;> linarith

end LightPentagon

end Jacobson.Certificate

import Jacobson.EffectiveSupportFiniteRootPartners
import Jacobson.EffectiveSupportFinitePadding
import Jacobson.PentagonBootstrap
import Jacobson.CertificateConsequences

namespace Jacobson

open Finset Filter Set FlagSampling MomentLimit
open EffectiveSupport.Sampling
open scoped BigOperators Topology

namespace FiniteModel

variable {V : Type} [Fintype V]

theorem pentagonTupleWeight_bounds (M : FiniteModel V) (r : Fin 5 → V) :
    M.pentagonTupleWeight r ∈ Icc (0:ℝ) 10 := by
  change 0 ≤ (∑ i : Fin 5, ∑ j : Fin 5, if i=j then 0 else M.weight (r i) (r j))/2 ∧
    (∑ i : Fin 5, ∑ j : Fin 5, if i=j then 0 else M.weight (r i) (r j))/2 ≤ 10
  constructor
  · apply div_nonneg _ (by norm_num)
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split <;> first | exact le_rfl | exact M.weight_nonneg _ _
  · have h (i : Fin 5) : (∑ j : Fin 5, if i=j then (0:ℝ) else 1) = 4 := by
      have he (j : Fin 5) : (if i=j then (0:ℝ) else 1) = 1-(if j=i then 1 else 0) := by
        by_cases hj : j=i <;> simp [hj,Ne.symm]
      simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,mul_one,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      norm_num
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).2
    calc
      _ ≤ ∑ i : Fin 5, ∑ j : Fin 5, if i=j then (0:ℝ) else 1 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        split <;> first | exact le_rfl | exact M.weight_le_one _ _
      _ = _ := by simp only [h]; norm_num

theorem pentagonTupleWeight_relabel (M : FiniteModel V) (r : Fin 5 → V) (e : Equiv.Perm (Fin 5)) :
    M.pentagonTupleWeight (r ∘ e) = M.pentagonTupleWeight r := by
  let f (a b : Fin 5) := if a=b then 0 else M.weight (r a) (r b)
  have h (i j : Fin 5) : (if i=j then 0 else M.weight (r (e i)) (r (e j))) = f (e i) (e j) := by
    unfold f
    simp only [e.injective.eq_iff]
  change (∑ i : Fin 5, ∑ j : Fin 5, if i=j then 0 else M.weight (r (e i)) (r (e j)))/2 =
    (∑ i : Fin 5, ∑ j : Fin 5, f i j)/2
  simp only [h]
  have he (i : Fin 5) : (∑ j : Fin 5, f (e i) (e j)) = ∑ j : Fin 5, f (e i) j :=
    Equiv.sum_comp e (f (e i))
  simp only [he]
  rw [Equiv.sum_comp e (fun a => ∑ j, f a j)]

def PentagonPattern (M : FiniteModel V) (r : Fin 5 → V) : Prop :=
  ∃ e : Equiv.Perm (Fin 5), ∀ i j, i ≠ j →
    asBool (M.color (r (e i)) (r (e j))) = Pentagon.red i j

noncomputable def pentagonBit (M : FiniteModel V) (r : Fin 5 → V) : Bool := by
  classical
  exact decide (M.PentagonPattern r)

theorem pentagonBit_true (M : FiniteModel V) (r : Fin 5 → V) :
    M.pentagonBit r = true ↔ M.PentagonPattern r := by
  classical
  unfold pentagonBit
  simp

namespace PentagonRoots

def unpad {M : FiniteModel V} {s : Color → ℝ} {hs : ∀ c, s c ∈ Icc (0:ℝ) 1}
    (r : PentagonRoots (M.pad s hs)) : PentagonRoots M where
  vertex := r.vertex
  positive := r.positive
  template := r.template

theorem unpad_weightSum_le {M : FiniteModel V} {s : Color → ℝ} {hs : ∀ c, s c ∈ Icc (0:ℝ) 1}
    (r : PentagonRoots (M.pad s hs)) : r.unpad.weightSum ≤ r.weightSum := by
  change M.pentagonTupleWeight r.vertex ≤ (M.pad s hs).pentagonTupleWeight r.vertex
  change (∑ i : Fin 5, ∑ j : Fin 5, if i=j then 0 else M.weight (r.vertex i) (r.vertex j))/2 ≤
    (∑ i : Fin 5, ∑ j : Fin 5, if i=j then 0 else (M.pad s hs).weight (r.vertex i) (r.vertex j))/2
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  split
  · exact le_rfl
  · let x := r.vertex i
    let y := r.vertex j
    change M.weight x y ≤ (1-s (M.color x y))*M.weight x y+s (M.color x y)
    nlinarith only [mul_nonneg (hs (M.color x y)).1 (sub_nonneg.mpr (M.weight_le_one x y))]

end PentagonRoots

end FiniteModel

namespace MomentLimit

open FiniteModel Certificate.LightPentagon

/-- Five independent draws from the same finite model, using the
unlabelled pentagon event and the ten actual root-edge weights. -/
noncomputable def Example.meanPentagonFactor (S : Example) : ℝ :=
  expect (sampleMass (I := Fin 5) S)
    (fun a => scoreFactor (S.model.pentagonBit a) (S.model.pentagonTupleWeight a))

noncomputable def Example.meanPentagonScore (S : Example) (threshold : ℝ) : ℝ :=
  expect (sampleMass (I := Fin 5) S)
    (fun a => scoreAt threshold (S.model.pentagonBit a) (S.model.pentagonTupleWeight a))

theorem meanPentagonScore_53_identity (S : Example) :
    S.meanPentagonScore (53/1000) = (100/53)*S.meanPentagonScore (1/10) +
      ((-47)/53)*S.meanPentagonFactor := by
  unfold Example.meanPentagonScore Example.meanPentagonFactor
  simp_rw [scoreAt_53_identity]
  exact expect_linear (sampleMass (I := Fin 5) S)
    (fun a => scoreAt (1/10) (S.model.pentagonBit a) (S.model.pentagonTupleWeight a))
    (fun a => scoreFactor (S.model.pentagonBit a) (S.model.pentagonTupleWeight a)) (100/53) ((-47)/53)

theorem light_root_of_positive_score (S : Example) {threshold : ℝ}
    (hpos : 0 < threshold) (hscore : 0 < S.meanPentagonScore threshold) :
    ∃ r : PentagonRoots S.model, r.weightSum < threshold := by
  let f (a : Fin 5 → S.V) := scoreAt threshold (S.model.pentagonBit a) (S.model.pentagonTupleWeight a)
  have hsome : ∃ a : Fin 5 → S.V, 0 < sampleMass S a*f a := by
    by_contra! h
    exact (not_lt_of_ge (Finset.sum_nonpos fun a _ => h a)) hscore
  obtain ⟨a,ha⟩ := hsome
  have hm : 0 ≤ sampleMass S a := Finset.prod_nonneg fun i _ => S.model.vertexMass_nonneg (a i)
  have hmass : 0 < sampleMass S a := by
    by_contra! h
    have hz := le_antisymm h hm
    rw [hz,zero_mul] at ha
    exact (lt_irrefl 0) ha
  have hx (i : Fin 5) : 0 < S.model.vertexMass (a i) := by
    by_contra! h
    have hz := le_antisymm h (S.model.vertexMass_nonneg (a i))
    have hzero : sampleMass S a = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    exact hmass.ne' hzero
  have hf : 0 < f a := pos_of_mul_pos_right ha hm
  have hp : S.model.pentagonBit a = true := by
    apply Bool.eq_true_of_not_eq_false
    intro he
    simp [f,he,scoreAt,scoreFactor] at hf
  obtain ⟨e,he⟩ := (S.model.pentagonBit_true a).1 hp
  have hlt : S.model.pentagonTupleWeight a < threshold := by
    have hb := S.model.pentagonTupleWeight_bounds a
    have h₀ : 0 ≤ scoreFactor true (S.model.pentagonTupleWeight a) := (scoreFactor_box true _ hb.1 hb.2).1
    have hh : 0 < scoreFactor true (S.model.pentagonTupleWeight a)*
        (1-S.model.pentagonTupleWeight a/threshold) := by
      simpa only [f,scoreAt,hp] using hf
    have hOne := sub_pos.mp (pos_of_mul_pos_right hh h₀)
    simpa only [one_mul] using (div_lt_iff₀ hpos).1 hOne
  let root : PentagonRoots S.model := ⟨a ∘ e,fun i => hx (e i),he⟩
  refine ⟨root,?_⟩
  change S.model.pentagonTupleWeight (a ∘ e) < threshold
  simpa only [S.model.pentagonTupleWeight_relabel a e] using hlt

end MomentLimit

namespace EffectiveSupport.Sampling.SequencePadding

open FiniteModel Certificate.LightPentagon

/-- The two limiting pentagon observations refer to the one padded
sequence. The positive score yields an actual light root in the
corresponding original models. -/
theorem frequently_light_roots {S : ℕ → Example} (P : SequencePadding S)
    (U : Ultrafilter ℕ) (hU : (↑U : Filter ℕ) ≤ atTop) {mean100 meanFactor : ℝ}
    (h100 : Tendsto (fun n => (P.paddedExample n).meanPentagonScore (1/10)) ↑U (𝓝 mean100))
    (hFactor : Tendsto (fun n => (P.paddedExample n).meanPentagonFactor) ↑U (𝓝 meanFactor))
    (hScore : (2184949338239110349:ℝ)/120000000000000000000 ≤ mean100)
    (hUpper : meanFactor ≤ 1/26) :
    ∃ᶠ n in atTop, ∃ r : PentagonRoots (S n).model, r.weightSum < 53/1000 := by
  let s := (100/53)*mean100+((-47)/53)*meanFactor
  have hs : 0 < s := (score_53_positive mean100 meanFactor s hScore hUpper rfl).2
  have hlim : Tendsto (fun n => (P.paddedExample n).meanPentagonScore (53/1000)) (↑U : Filter ℕ) (𝓝 s) := by
    simpa only [meanPentagonScore_53_identity] using
      (h100.const_mul (100/53)).add (hFactor.const_mul ((-47)/53))
  have he : ∀ᶠ n in (↑U : Filter ℕ), ∃ r : PentagonRoots (S n).model, r.weightSum < 53/1000 := by
    filter_upwards [tendsto_const_nhds.eventually_lt hlim hs] with n hn
    obtain ⟨r,hr⟩ := light_root_of_positive_score (P.paddedExample n) (by norm_num) hn
    have hr' : r.weightSum < 53/1000 := hr
    exact ⟨r.unpad (hs := P.unit_interval n),(r.unpad_weightSum_le (hs := P.unit_interval n)).trans_lt hr'⟩
  exact he.frequently.filter_mono hU

end EffectiveSupport.Sampling.SequencePadding

namespace CappedLimit

open FiniteModel StationaryReduction EffectiveSupport

theorem eventually_anchor_fee_sum_lower {S : ℕ → Example} {t : ℝ}
    (hlim : Tendsto (fun n => (S n).model.bothFees) atTop (𝓝 (t,t)))
    (hbase : baseCost ≤ t) :
    ∀ᶠ n in atTop, 1/5-Pentagon.costGap ≤ (S n).model.fee .red+(S n).model.fee .blue := by
  have hlt : (49999120147/500000000000:ℝ) < t :=
    (by norm_num [baseCost] : (49999120147/500000000000:ℝ) < baseCost).trans_le hbase
  filter_upwards [tendsto_const_nhds.eventually_lt hlim.fst_nhds hlt,
    tendsto_const_nhds.eventually_lt hlim.snd_nhds hlt] with n hr hb
  change (49999120147/500000000000:ℝ) < (S n).model.fee .red at hr
  change (49999120147/500000000000:ℝ) < (S n).model.fee .blue at hb
  unfold Pentagon.costGap
  linarith only [hr,hb]

theorem exists_finite_anchor_inputs {S : ℕ → Example} {price : ℕ → ℝ} {t θ : ℝ}
    (hlim : Tendsto (fun n => ((S n).model.bothFees,price n)) atTop (𝓝 ((t,t),θ)))
    (hprice : ∀ n, price n ≤ 1/2) (hstat : ∀ n, RowStationary (S n).model (price n))
    (hθ : 2491/5000 < θ) (hbase : baseCost ≤ t) (ht : t < 1/10)
    (hLight : ∃ᶠ n in atTop, ∃ r : PentagonRoots (S n).model, r.weightSum < 53/1000) :
    ∃ n, ∃ r : PentagonRoots (S n).model, r.NearMinimum Pentagon.rootTolerance ∧
      r.weightSum ≤ Pentagon.rootWeightBound ∧
      (∀ x, 0 < (S n).model.vertexMass x →
        |(S n).model.centeredTotalRowFee x| ≤ Pentagon.defectScale) ∧
      (∀ i, 1/5-Pentagon.costGap-Pentagon.defectScale ≤ (S n).model.totalRowFee (r.vertex i)) ∧
      1/5-Pentagon.costGap ≤ (S n).model.fee .red+(S n).model.fee .blue ∧
      (S n).model.fee .red < 1/10 ∧ (S n).model.fee .blue < 1/10 := by
  have hTail := (eventually_root_degree_bounds hlim hprice hstat hθ ht).and
    (eventually_anchor_fee_sum_lower hlim.fst_nhds hbase)
  obtain ⟨n,⟨r₀,hW₀⟩,⟨⟨hFr,hFb⟩,hD⟩,hfloor⟩ := (hLight.and_eventually hTail).exists
  obtain ⟨r,hm,hW⟩ := r₀.exists_minimum_of_light hW₀ (fun x hx => (hD x hx).2.1)
  have hκ : 0 ≤ Pentagon.rootTolerance := by norm_num [Pentagon.rootTolerance]
  have hWeight : r.weightSum ≤ Pentagon.rootWeightBound := by
    unfold Pentagon.rootWeightBound Pentagon.defectScale
    linarith only [hW,hκ]
  refine ⟨n,r,hm.nearMinimum hκ,hWeight,fun x hx => (hD x hx).1,?_,hfloor,hFr,hFb⟩
  intro i
  have hd := (hD (r.vertex i) (r.positive i)).2.2.1
  have ht₀ : (49999120147/500000000000:ℝ) ≤ t :=
    (by norm_num [baseCost] : (49999120147/500000000000:ℝ) ≤ baseCost).trans hbase
  unfold Pentagon.costGap Pentagon.defectScale
  linarith only [hd,ht₀]

end CappedLimit

#print axioms MomentLimit.light_root_of_positive_score
#print axioms EffectiveSupport.Sampling.SequencePadding.frequently_light_roots
#print axioms CappedLimit.exists_finite_anchor_inputs

end Jacobson

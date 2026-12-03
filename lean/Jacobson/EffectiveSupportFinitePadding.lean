import Jacobson.EffectiveSupportFiniteSequence
import Jacobson.Padding

namespace Jacobson

open Set Filter
open scoped Topology NNReal

namespace FiniteModel

open EffectiveSupport FlagSampling

variable {V : Type} [Fintype V]

private theorem meanEdge_linear' (M : FiniteModel V) (f g : V → V → ℝ) (a b : ℝ) :
    M.meanEdge (fun x y => a*f x y+b*g x y) = a*M.meanEdge f+b*M.meanEdge g := by
  unfold meanEdge
  simp_rw [expect_linear]

private theorem meanEdge_add' (M : FiniteModel V) (f g : V → V → ℝ) :
    M.meanEdge (fun x y => f x y+g x y) = M.meanEdge f+M.meanEdge g := by
  simpa only [one_mul] using M.meanEdge_linear' f g 1 1

private theorem meanEdge_sub' (M : FiniteModel V) (f g : V → V → ℝ) :
    M.meanEdge (fun x y => f x y-g x y) = M.meanEdge f-M.meanEdge g := by
  simpa only [one_mul,neg_one_mul,← sub_eq_add_neg] using M.meanEdge_linear' f g 1 (-1)

private theorem meanEdge_weight_eq_fee (M : FiniteModel V) :
    M.meanEdge M.weight = M.fee .red+M.fee .blue := by
  have h (x y : V) : M.weight x y = M.colorWeight .red x y+M.colorWeight .blue x y := by
    cases he : M.color x y <;> simp [colorWeight,he]
  conv_lhs => rw [show M.weight = _ from funext fun x => funext fun y => h x y]
  exact M.meanEdge_add' (M.colorWeight .red) (M.colorWeight .blue)

/-- Variance can decrease under padding by at most the sum of the
increases in the red and blue fees. -/
theorem weightVariance_le_pad (M : FiniteModel V) (s : Color → ℝ)
    (hs : ∀ c, s c ∈ Icc (0:ℝ) 1) :
    M.weightVariance ≤ (M.pad s hs).weightVariance +
      (((M.pad s hs).fee .red+(M.pad s hs).fee .blue)-(M.fee .red+M.fee .blue)) := by
  let P := M.pad s hs
  have h (x y : V) : variance (M.weight x y) ≤
      variance (P.weight x y)+(P.weight x y-M.weight x y) := by
    have hmono : M.weight x y ≤ P.weight x y := by
      change M.weight x y ≤ (1-s (M.color x y))*M.weight x y+s (M.color x y)
      nlinarith only [mul_nonneg (hs (M.color x y)).1 (sub_nonneg.mpr (M.weight_le_one x y))]
    have hpoint := variance_before_le_variance_after_add_increment hmono (P.weight_le_one x y)
    unfold variance
    linarith only [hpoint]
  have hav := expect_mono M.vertexMass_nonneg fun x => expect_mono M.vertexMass_nonneg (h x)
  change M.weightVariance ≤ M.meanEdge (fun x y =>
    variance (P.weight x y)+(P.weight x y-M.weight x y)) at hav
  rw [M.meanEdge_add',M.meanEdge_sub', M.meanEdge_weight_eq_fee,
    show M.meanEdge P.weight = P.meanEdge P.weight from rfl,P.meanEdge_weight_eq_fee] at hav
  exact hav

/-- The affine parameter sending one color fee to one tenth. -/
noncomputable def tenthPaddingParameter (M : FiniteModel V) (c : Color) : ℝ :=
  (1/10-M.fee c)/(M.colorMass c-M.fee c)

theorem tenthPaddingParameter_bounds (M : FiniteModel V) (lo : ∀ c, M.fee c ≤ 1/10) (c : Color) :
    M.tenthPaddingParameter c ∈ Icc (0:ℝ) 1 ∧
      M.tenthPaddingParameter c ≤ (15/2)*(1/10-M.fee c) := by
  have hd : 2/15 ≤ M.colorMass c-M.fee c := by
    linarith only [M.colorMass_lower c,lo c,lo (other c)]
  have hpos : 0 < M.colorMass c-M.fee c := by linarith
  have hnum : 0 ≤ 1/10-M.fee c := sub_nonneg.mpr (lo c)
  unfold tenthPaddingParameter
  refine ⟨⟨div_nonneg hnum hpos.le,(div_le_one hpos).2 (by linarith only [hd,M.fee_nonneg c])⟩,?_⟩
  calc
    _ ≤ (1/10-M.fee c)/(2/15) := div_le_div_of_nonneg_left hnum (by norm_num) hd
    _ = _ := by ring

theorem tenthPadding_fee (M : FiniteModel V) (lo : ∀ c, M.fee c ≤ 1/10) (c : Color) :
    (M.pad M.tenthPaddingParameter (fun c => (M.tenthPaddingParameter_bounds lo c).1)).fee c = 1/10 := by
  rw [M.pad_fee]
  have hd : 0 < M.colorMass c-M.fee c := by
    linarith only [M.colorMass_lower c,lo c,lo (other c)]
  have h := div_mul_cancel₀ (1/10-M.fee c) hd.ne'
  unfold tenthPaddingParameter
  nlinarith only [h]

#print axioms weightVariance_le_pad
#print axioms tenthPadding_fee

end FiniteModel

namespace EffectiveSupport.Sampling

open MomentLimit

/-- One simultaneous color padding of the original sequence. The
padding is exactly balanced at one tenth on its tail. -/
structure SequencePadding (S : ℕ → Example) where
  parameter : ℕ → Color → ℝ
  unit_interval : ∀ n c, parameter n c ∈ Icc (0:ℝ) 1
  near_tenth : ∀ᶠ n in atTop, ∀ c,
    ((S n).model.pad (parameter n) (unit_interval n)).fee c = 1/10
  parameter_bound : ∀ᶠ n in atTop, ∀ c,
    parameter n c ≤ (15/2)*(1/10-(S n).model.fee c)

namespace SequencePadding

variable {S : ℕ → Example}

noncomputable def model (P : SequencePadding S) (n : ℕ) : FiniteModel (S n).V :=
  (S n).model.pad (P.parameter n) (P.unit_interval n)

noncomputable def paddedExample (P : SequencePadding S) (n : ℕ) : Example :=
  ⟨(S n).V,(S n).finite,P.model n⟩

theorem exists_of_fee_limit {t : ℝ} (ht : t < 1/10)
    (hFee : Tendsto (fun n => (S n).model.bothFees) atTop (𝓝 (t,t))) :
    Nonempty (SequencePadding S) := by
  have hchoose (n : ℕ) : ∃ p : Color → ℝ, ∃ hp : ∀ c, p c ∈ Icc (0:ℝ) 1,
    (∀ c, (S n).model.fee c ≤ 1/10) →
    ∀ c, ((S n).model.pad p hp).fee c = 1/10 ∧ p c ≤ (15/2)*(1/10-(S n).model.fee c) := by
    by_cases hlo : ∀ c, (S n).model.fee c ≤ 1/10
    · refine ⟨(S n).model.tenthPaddingParameter,fun c => ((S n).model.tenthPaddingParameter_bounds hlo c).1,?_⟩
      exact fun _ c => ⟨(S n).model.tenthPadding_fee hlo c,((S n).model.tenthPaddingParameter_bounds hlo c).2⟩
    · exact ⟨fun _ => 0,fun _ => ⟨le_rfl,zero_le_one⟩,fun h => (hlo h).elim⟩
  choose p hp hb using hchoose
  have hlo : ∀ᶠ n in atTop, ∀ c, (S n).model.fee c ≤ 1/10 := by
    filter_upwards [hFee.fst_nhds.eventually_lt tendsto_const_nhds ht,
      hFee.snd_nhds.eventually_lt tendsto_const_nhds ht] with n hr hb c
    cases c
    · exact hr.le
    · exact hb.le
  exact ⟨⟨p,hp,hlo.mono fun n h c => (hb n h c).1,hlo.mono fun n h c => (hb n h c).2⟩⟩

theorem variance_bound_for_original {U : Ultrafilter ℕ} {price : ℕ → ℝ}
    (P : SequencePadding S) (D : CappedSequenceLaws U S price)
    (hU : (↑U : Filter ℕ) ≤ atTop)
    {t V : ℝ} (hlim : Tendsto (fun n => (S n).model.bothFees) atTop (𝓝 (t,t)))
    (hV : ∀ ε > 0, ∀ᶠ n in (↑U : Filter ℕ), (P.model n).weightVariance ≤ V+ε) :
    lawVariance D.ν ≤ V+1/5-2*t := by
  apply D.variance_le_of_upper
  intro ε hε
  have hsum := (hlim.fst_nhds.add hlim.snd_nhds).mono_left hU
  have he : t+t-ε/2 < t+t := by linarith
  filter_upwards [P.near_tenth.filter_mono hU,hV (ε/2) (by positivity),
    tendsto_const_nhds.eventually_lt hsum he] with n hn hv hs
  have hR : (P.model n).fee .red = 1/10 := hn .red
  have hB : (P.model n).fee .blue = 1/10 := hn .blue
  have hpad := (S n).model.weightVariance_le_pad (P.parameter n) (P.unit_interval n)
  change (S n).model.weightVariance ≤ (P.model n).weightVariance +
    (((P.model n).fee .red+(P.model n).fee .blue)-((S n).model.fee .red+(S n).model.fee .blue)) at hpad
  change t+t-ε/2 < (S n).model.fee .red+(S n).model.fee .blue at hs
  linarith only [hpad,hR,hB,hv,hs]

end SequencePadding

/-- Apply both effective-support comparisons using the same original
capped sequence and the same affine padding. -/
theorem theta_gt4982_of_sequence_padding {S : ℕ → Example} {price : ℕ → ℝ} {U : Ultrafilter ℕ}
    (D : CappedSequenceLaws U S price) (P : SequencePadding S)
    (hU : (↑U : Filter ℕ) ≤ atTop)
    {t : ℝ≥0} {θ : ℝ}
    (hlim : Tendsto (fun n => ((S n).model.bothFees,price n)) atTop (𝓝 (((t:ℝ),(t:ℝ)),θ)))
    (ht₀ : baseCost ≤ (t:ℝ)) (ht₁ : (t:ℝ) ≤ 1/10)
    (hmin : ∀ v ∈ FiniteModel.attainable, (t:ℝ) ≤ max v.1 v.2)
    (hUniversal : ∀ ε > 0, ∀ᶠ n in (↑U : Filter ℕ),
      (P.model n).weightVariance ≤ 3297/1000000+ε)
    (hConditional : 12394/25000 < θ → ∀ ε > 0, ∀ᶠ n in (↑U : Filter ℕ),
      (P.model n).weightVariance ≤ 219/125000+ε) :
    2491/5000 < θ := by
  have h₁ := P.variance_bound_for_original D hU hlim.fst_nhds hUniversal
  have ht := D.theta_gt4966 hU hlim ht₀ ht₁ hmin (by linarith)
  have hpre : 12394/25000 < θ := (by norm_num : (12394/25000:ℝ) ≤ 2483/5000).trans_lt ht
  have h₂ := P.variance_bound_for_original D hU hlim.fst_nhds (hConditional hpre)
  exact D.theta_gt4982 hU hlim ht₀ ht₁ hmin (by linarith)

#print axioms SequencePadding.exists_of_fee_limit
#print axioms SequencePadding.variance_bound_for_original
#print axioms theta_gt4982_of_sequence_padding

end EffectiveSupport.Sampling

end Jacobson

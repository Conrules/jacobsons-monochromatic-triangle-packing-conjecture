import Jacobson.FiniteSampler
import Jacobson.EffectiveSupportWeakSampling

/-! Exact equivalence between the finite fractional lower bound and exclusion
of a single feasible probability kernel with two cheap color fees. -/

namespace Jacobson.KernelCriterion

open FiniteEmbedding MeasureTheory EffectiveSupport EffectiveSupport.Sampling
open FiniteCoverStatistics Certificate.Sampling Finset Filter
open scoped Topology

variable {V : Type*} [DecidableEq V]

private noncomputable def ends (e : Edge V) : V × V :=
  let p := card_eq_two.mp e.property
  (p.choose,p.choose_spec.choose)

private theorem ends_eq (e : Edge V) : e.val = {(ends e).1,(ends e).2} :=
  (card_eq_two.mp e.property).choose_spec.choose_spec.2

private noncomputable def descend {A : Type*} (f : V → V → A) (e : Edge V) : A :=
  f (ends e).1 (ends e).2

private theorem descend_pair {A : Type*} (f : V → V → A) (sym : ∀ x y, f x y = f y x)
    (x y : V) (h : x ≠ y) : descend f (pair x y h) = f x y := by
  have hh := (pair_value_iff ..).mp (ends_eq (pair x y h))
  unfold descend
  rcases hh with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [← ha,← hb]
  · rw [← ha,← hb]; exact sym y x

noncomputable def coloring (G : FiniteCover V) : Coloring V :=
  fun e => FiniteModel.fromBool (descend G.color e)

theorem coloring_pair (G : FiniteCover V) (x y : V) (h : x ≠ y) :
    coloring G (pair x y h) = FiniteModel.fromBool (G.color x y) := by
  rw [coloring, descend_pair _ G.color_symm]

noncomputable def colorCover (G : FiniteCover V) (c : Bool) (e : Edge V) : ℝ :=
  if descend G.color e = c then descend G.weight e else 0

theorem colorCover_pair (G : FiniteCover V) (c : Bool) (x y : V) (h : x ≠ y) :
    colorCover G c (pair x y h) = if G.color x y = c then G.weight x y else 0 := by
  rw [colorCover,descend_pair _ G.color_symm,descend_pair _ G.weight_symm]

private theorem colorCover_bound (G : FiniteCover V) (c : Bool) (e : Edge V) :
    0 ≤ colorCover G c e ∧ colorCover G c e ≤ 1 := by
  unfold colorCover
  split
  · exact ⟨G.weight_nonneg _ _, G.weight_le_one _ _⟩
  · norm_num

theorem colorCover_feasible [Fintype V] (G : FiniteCover V) (c : Bool) :
    IsFractionalCover (coloring G) (FiniteModel.fromBool c) (colorCover G c) := by
  classical
  refine ⟨fun e => (colorCover_bound G c e).1, ?_, ?_⟩
  · intro e he
    exact if_neg (fun hc => he (congrArg FiniteModel.fromBool hc))
  · intro t ht
    obtain ⟨x,y,z,hxy,hxz,hyz,hv⟩ := card_eq_three.mp t.property
    have heq : t = triple hxy hxz hyz := Subtype.ext hv
    subst t
    rw [three_edges]
    have hh {e : Edge V} (he : e ∈ triangleEdges (triple hxy hxz hyz)) : descend G.color e = c := by
      have hc := ht e (mem_triangleEdges.mp he)
      change FiniteModel.fromBool (descend G.color e) = FiniteModel.fromBool c at hc
      cases he' : descend G.color e <;> cases c <;> simp_all [FiniteModel.fromBool]
    have h1 := hh (e := pair x y hxy) (by simp [three_edges])
    have h2 := hh (e := pair x z hxz) (by simp [three_edges])
    have h3 := hh (e := pair y z hyz) (by simp [three_edges])
    rw [descend_pair _ G.color_symm] at h1 h2 h3
    have hcov := G.triangle hxy hxz hyz (h1.trans h2.symm) (h1.trans h3.symm)
    have inj (a b : Edge V) (v : V) (hv : v ∈ a.val) (hv' : v ∉ b.val) : a ≠ b :=
      fun he => hv' (he ▸ hv)
    have hab := inj (pair x y hxy) (pair x z hxz) y (by simp [pair])
      (by simp [pair,Ne.symm hxy,hyz])
    have hac := inj (pair x y hxy) (pair y z hyz) x (by simp [pair]) (by simp [pair,hxy,hxz])
    have hbc := inj (pair x z hxz) (pair y z hyz) x (by simp [pair]) (by simp [pair,hxy,hxz])
    simp [hab,hac,hbc,colorCover_pair,h1,h2,h3]
    linarith only [hcov]

noncomputable def asTwoCovers {n : ℕ} (G : FiniteCover (Fin n)) : TwoCovers n :=
  ⟨coloring G,colorCover G false,colorCover G true,colorCover_feasible G false,colorCover_feasible G true,
    fun e => (colorCover_bound G false e).2,fun e => (colorCover_bound G true e).2⟩

theorem law_fee {n : ℕ} (G : FiniteCover (Fin n)) (c : Bool) :
    (∫ w : WeightLimits.Weight, (w:ℝ) ∂(empiricalLaw G c : Measure WeightLimits.Weight)) =
      2 * coverMass (colorCover G c) / (n:ℝ)^2 := by
  rw [empiricalLaw_integral]
  change pairAverage (fun x y => if x ≠ y ∧ G.color x y = c then G.weight x y else 0) = _
  have hp (x y : Fin n) : (if x ≠ y ∧ G.color x y = c then G.weight x y else (0:ℝ)) =
      extend 0 (colorCover G c) x y := by
    by_cases h : x = y
    · subst y; simp [FiniteEmbedding.extend]
    · simp [FiniteEmbedding.extend,h,colorCover_pair]
  simp only [hp,pairAverage,EffectiveSupport.average,Fintype.card_fin,← Finset.sum_div]
  rw [ordered_sum]
  simp only [mul_zero,add_zero]
  ring

/-- Both inequalities in this predicate refer to the same sampled kernel.
The color encodings false and true are red and blue respectively. -/
def KernelLowerBound : Prop :=
  ∀ (Ω : Type) (_s : MeasurableSpace Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : DecoratedSampler Ω), FeasibleDecoratedModel μ 1 K.color K.weight →
      (1/10 : ℝ) ≤ max (∫ v, edgeFee K false v ∂seedLaw μ FeeSlot)
                       (∫ v, edgeFee K true v ∂seedLaw μ FeeSlot)

private theorem law_fee_kernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (K : DecoratedSampler Ω)
    (M : FeasibleDecoratedModel μ 1 K.color K.weight) (c : Bool) :
    (∫ w : WeightLimits.Weight, (w:ℝ) ∂(M.compactColorWeightLaw c : Measure WeightLimits.Weight)) =
      ∫ v, edgeFee K c v ∂seedLaw μ FeeSlot := by
  have h := M.powerObservation_mean c 1
  have hp : (M.powerObservation c 1).mean μ = ∫ v, edgeFee K c v ∂seedLaw μ FeeSlot := by
    unfold FeasibleDecoratedModel.powerObservation FeasibleDecoratedModel.coloredObservation
      EdgeObservation.mean edgeFee
    simp only [pow_one]
    rfl
  rw [hp] at h
  simpa only [pow_one] using h.symm

theorem cover_iff_kernel : CoverJacobsonLowerBound ↔ KernelLowerBound := by
  constructor
  · intro h Ω s μ _ K M
    obtain ⟨G,_,hG⟩ := M.exists_weakly_convergent_samples
    let size (k : ℕ) := (k+1)^3
    let f (c : Bool) (k : ℕ) := 2 * coverMass (colorCover (G k) c) / (size k:ℝ)^2
    let fee (c : Bool) := ∫ v, edgeFee K c v ∂seedLaw μ FeeSlot
    have lim (c : Bool) : Tendsto (f c) atTop (𝓝 (fee c)) := by
      let test : C(WeightLimits.Weight,ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
      have hc := (FiniteMeasure.continuous_integral_continuousMap test).continuousAt.tendsto.comp (hG c)
      change Tendsto (fun k => ∫ w : WeightLimits.Weight, (w:ℝ) ∂(empiricalLaw (G k) c : Measure _))
        atTop (𝓝 (∫ w : WeightLimits.Weight, (w:ℝ) ∂(M.compactColorWeightLaw c : Measure _))) at hc
      simpa only [law_fee, law_fee_kernel] using hc
    by_contra! hh
    change max (fee false) (fee true) < 1/10 at hh
    let ε := (1/10 - max (fee false) (fee true))/4
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨N,hN⟩ := h ε hε
    have hl : ∀ᶠ k : ℕ in atTop, 1/10-2*ε ≤ max (f false k) (f true k) := by
      filter_upwards [eventually_ge_atTop N] with k hk
      have hsize : N ≤ size k := hk.trans (by dsimp [size]; nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) (k+1)])
      have hs : (0:ℝ) < size k := by dsimp [size]; positivity
      have ha (c : Bool) (hc : (1/20-ε)*(size k:ℝ)^2 ≤ coverMass (colorCover (G k) c)) :
          1/10 - 2*ε ≤ f c k := by
        apply (le_div_iff₀ (sq_pos_of_pos hs)).mpr
        nlinarith only [hc]
      rcases hN (size k) hsize (coloring (G k)) _ _ (colorCover_feasible (G k) false)
        (colorCover_feasible (G k) true) with hR|hB
      · exact (ha false hR).trans (le_max_left ..)
      · exact (ha true hB).trans (le_max_right ..)
    have h' := ge_of_tendsto ((lim false).max (lim true)) hl
    dsimp only [ε] at h'
    linarith
  · intro h
    by_contra hn
    obtain ⟨n,M,hr,hb⟩ := FiniteEmbedding.cheap_model_of_not_cover_lower hn
    have bk := h (Fin n) inferInstance M.seedMeasure M.sampler M.sampler_feasible
    rw [M.sampler_edge_fee false, M.sampler_edge_fee true] at bk
    exact (max_lt hr hb).not_ge bk

theorem fractional_iff_kernel : FractionalJacobsonLowerBound ↔ KernelLowerBound :=
  coverJacobsonLower_iff_fractional.symm.trans cover_iff_kernel

end Jacobson.KernelCriterion

import Jacobson.EffectiveSupportPackingLimit
import Jacobson.EffectiveSupportMinimalFees
import Jacobson.KernelCriterion

namespace Jacobson.EffectiveSupport.Sampling

open MeasureTheory Filter Set
open Jacobson.WeightLimits Jacobson.KernelCriterion Jacobson.FiniteEmbedding
open FiniteCoverStatistics CompactPacking
open scoped BigOperators Topology NNReal

private noncomputable def normalizedScale (n : ℕ) : ℝ≥0 := 2/(n:ℝ≥0)^2

private noncomputable def coverWeight {n : ℕ} (G : FiniteCover (Fin n)) (c : Bool)
    (e : Edge (Fin n)) : Weight :=
  ⟨colorCover G c e, (colorCover_feasible G c).1 e, by
    cases c
    · exact (asTwoCovers G).red_capped e
    · exact (asTwoCovers G).blue_capped e⟩

private theorem fromBool_injective : Function.Injective FiniteModel.fromBool := by
  intro a b h
  cases a <;> cases b <;> simp_all [FiniteModel.fromBool]

theorem empiricalLaw_eq_lpLaw {n : ℕ} (G : FiniteCover (Fin n)) (c : Bool) :
    empiricalLaw G c = coloredEdgeLaw (coloring G) (FiniteModel.fromBool c)
      (coverWeight G c) (normalizedScale n) := by
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  rw [empiricalLaw_integral, coloredEdgeLaw_integral]
  let F (e : Edge (Fin n)) := if coloring G e = FiniteModel.fromBool c then f (coverWeight G c e) else 0
  have hpoint (u v : Fin n) : (if u ≠ v ∧ G.color u v = c then
      f (⟨G.weight u v,G.weight_nonneg u v,G.weight_le_one u v⟩ : Weight) else 0) = FiniteEmbedding.extend 0 F u v := by
    by_cases huv : u = v
    · simp [FiniteEmbedding.extend,huv]
    · rw [FiniteEmbedding.extend, dif_neg huv]
      unfold F
      rw [coloring_pair]
      by_cases hc : G.color u v = c
      · have hweights : coverWeight G c (pair u v huv) =
            (⟨G.weight u v,G.weight_nonneg u v,G.weight_le_one u v⟩ : Weight) := by
          apply Subtype.ext
          exact (colorCover_pair G c u v huv).trans (if_pos hc)
        simp [huv,hc,hweights]
      · have hnc : FiniteModel.fromBool (G.color u v) ≠ FiniteModel.fromBool c :=
          fun h => hc (fromBool_injective h)
        simp [huv,hc,hnc]
  change (pairAverage (fun u v => if u ≠ v ∧ G.color u v = c then
    f (⟨G.weight u v,G.weight_nonneg u v,G.weight_le_one u v⟩ : Weight) else 0)) =
    (normalizedScale n : ℝ)*∑ e, F e
  simp only [hpoint, pairAverage_eq_pair_sum, Fintype.sum_prod_type, Fintype.card_fin, ordered_sum,
    normalizedScale, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat, mul_zero, add_zero]
  unfold coverMass
  ring

/-- Weak laws of the same balanced minimizing sequence admit tight
packing measures. The sequence is an input of actual finite covers. -/
theorem exists_tight_decomposition_at_finite_floor
    {sz : ℕ → ℕ} (hpos : ∀ n, 0 < sz n) (hsize : Tendsto sz atTop atTop)
    (G : ∀ n, FiniteCover (Fin (sz n))) (edge : Bool → FiniteMeasure Weight)
    (hEdge : ∀ c, Tendsto (fun n => empiricalLaw (G n) c) atTop (𝓝 (edge c)))
    (t : ℝ≥0) (ht : 0 < (t:ℝ))
    (hfee : ∀ c, (∫ w : Weight, (w:ℝ) ∂(edge c : Measure Weight)) = (t:ℝ))
    (hmin : ∀ v ∈ FiniteModel.attainable, (t:ℝ) ≤ max v.1 v.2) :
    ∀ c, ∃ τ : FiniteMeasure Weights, ∃ δ : FiniteMeasure Weight,
      edge c = loaded τ + δ ∧ τ.mass = t ∧
      (∀ᵐ w ∂(δ : Measure Weight), w = zeroWeight) ∧
      ∀ᵐ x ∂(τ : Measure Weights), wSum x = 1 := by
  choose x y hx hy hopt hy₁ using fun (n : ℕ) (c : Bool) =>
    exists_optimal_packing_cover (coloring (G n)) (FiniteModel.fromBool c)
  let optCover (n : ℕ) : TwoCovers (sz n) :=
    ⟨coloring (G n),y n false,y n true,hy n false,hy n true,hy₁ n false,hy₁ n true⟩
  let orig (n : ℕ) := (ofCovers (hpos n) (asTwoCovers (G n))).bothFees
  let opt (n : ℕ) := (ofCovers (hpos n) (optCover n)).bothFees
  let ρ (n : ℕ) := normalizedScale (sz n)
  let origFee (c : Bool) (n : ℕ) := (ρ n:ℝ)*coverMass (colorCover (G n) c)
  let packFee (c : Bool) (n : ℕ) := (ρ n:ℝ)*packingMass (x n c)
  let diag (n : ℕ) := 1/(sz n : ℝ)
  have hOrig (n : ℕ) : orig n = (origFee false n + diag n,origFee true n) := by
    have hn : (sz n:ℝ) ≠ 0 := by exact_mod_cast (hpos n).ne'
    apply Prod.ext <;>
      simp only [orig,FiniteModel.bothFees,ofCovers_fee,TwoCovers.colorFunction,asTwoCovers,
        origFee,ρ,normalizedScale,diag,NNReal.coe_div,NNReal.coe_pow,NNReal.coe_natCast,
        NNReal.coe_ofNat,if_true,if_false,reduceCtorEq,mul_one,mul_zero,add_zero] <;> field_simp
  have hOpt (n : ℕ) : opt n = (packFee false n + diag n,packFee true n) := by
    have hn : (sz n:ℝ) ≠ 0 := by exact_mod_cast (hpos n).ne'
    apply Prod.ext <;>
      simp only [opt,FiniteModel.bothFees,ofCovers_fee,TwoCovers.colorFunction,optCover,
        packFee,ρ,normalizedScale,diag,NNReal.coe_div,NNReal.coe_pow,NNReal.coe_natCast,
        NNReal.coe_ofNat,if_true,if_false,reduceCtorEq,mul_one,mul_zero,add_zero,
        hopt n false,hopt n true] <;> field_simp
  have hDiag : Tendsto diag atTop (𝓝 0) := by
    have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun w : ℝ => w⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h : Tendsto (fun n => (sz n:ℝ)⁻¹) atTop (𝓝 0) := hinv.comp (hcast.comp hsize)
    simpa only [diag,one_div] using h
  have hOrigFee (c : Bool) : Tendsto (origFee c) atTop (𝓝 (t:ℝ)) := by
    let f : C(Weight,ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
    have h := (FiniteMeasure.continuous_integral_continuousMap f).continuousAt.tendsto.comp (hEdge c)
    change Tendsto (fun n => ∫ w : Weight, (w:ℝ) ∂(empiricalLaw (G n) c : Measure Weight))
      atTop (𝓝 (∫ w : Weight, (w:ℝ) ∂(edge c : Measure Weight))) at h
    simpa only [law_fee,hfee,origFee,ρ,normalizedScale,NNReal.coe_div,NNReal.coe_pow,
      NNReal.coe_natCast,NNReal.coe_ofNat,div_mul_eq_mul_div] using h
  have hOrigR : Tendsto (fun n => (orig n).1) atTop (𝓝 (t:ℝ)) := by
    simpa only [hOrig,add_zero] using (hOrigFee false).add hDiag
  have hOrigB : Tendsto (fun n => (orig n).2) atTop (𝓝 (t:ℝ)) := by
    simpa only [hOrig] using hOrigFee true
  have hv (n : ℕ) : opt n ∈ FiniteModel.attainable :=
    ⟨Fin (sz n),inferInstance,ofCovers (hpos n) (optCover n),rfl⟩
  have hCmp (n : ℕ) (c : Bool) : packFee c n ≤ origFee c n :=
    mul_le_mul_of_nonneg_left (packingMass_le_coverMass (hx n c) (colorCover_feasible (G n) c)) (ρ n).coe_nonneg
  have hCmp' (n : ℕ) : (opt n).1 ≤ (orig n).1 ∧ (opt n).2 ≤ (orig n).2 := by
    rw [hOrig,hOpt]
    exact ⟨add_le_add (hCmp n false) le_rfl,hCmp n true⟩
  obtain ⟨hDR,hDB⟩ := fee_deficits_tendsto_zero orig opt ht hv hmin hOrigR hOrigB hCmp'
  have hDeficit (c : Bool) : Tendsto (fun n => origFee c n-packFee c n) atTop (𝓝 0) := by
    cases c
    · simpa only [hOrig,hOpt,add_sub_add_right_eq_sub] using hDR
    · simpa only [hOrig,hOpt] using hDB
  have hPack (c : Bool) : Tendsto (packFee c) atTop (𝓝 (t:ℝ)) := by
    simpa only [sub_zero,sub_sub_cancel] using (hOrigFee c).sub (hDeficit c)
  intro c
  have hE : Tendsto (fun n => coloredEdgeLaw (coloring (G n)) (FiniteModel.fromBool c)
      (coverWeight (G n) c) (ρ n)) atTop (𝓝 (edge c)) := by
    simpa only [empiricalLaw_eq_lpLaw] using hEdge c
  have hMass (n : ℕ) : (coloredEdgeLaw (coloring (G n)) (FiniteModel.fromBool c)
      (coverWeight (G n) c) (ρ n)).mass ≤ 1 := by
    exact_mod_cast (show ((coloredEdgeLaw (coloring (G n)) (FiniteModel.fromBool c)
      (coverWeight (G n) c) (ρ n)).mass : ℝ) ≤ 1 by
      rw [← empiricalLaw_eq_lpLaw]
      have : Nonempty (Fin (sz n)) := ⟨⟨0,hpos n⟩⟩
      exact empiricalLaw_mass_le_one (G n) c)
  have hD : Tendsto (fun n => (ρ n:ℝ)*
      (coverMass (fun e => (coverWeight (G n) c e:ℝ))-packingMass (x n c))) atTop (𝓝 0) := by
    simp only [mul_sub]
    exact hDeficit c
  exact exists_tight_limit_of_finite_lp
    (V := fun n => Fin (sz n)) (fun n => coloring (G n)) (FiniteModel.fromBool c)
    (fun n => coverWeight (G n) c) (fun n => x n c) ρ (edge c)
    (fun n => hx n c) (fun n => colorCover_feasible (G n) c) hE t 1 hMass (hPack c) hD

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ}
variable {color : Ω × Ω × Ω → Bool} {weight : Ω × Ω × Ω → ℝ}

/-- At a balanced positive floor of the finite model fees, each color of
the sampled model has a tight packing measure. -/
theorem FeasibleDecoratedModel.exists_tight_data_at_balanced_floor
    (M : FeasibleDecoratedModel μ q color weight) (t : ℝ≥0) (ht : 0 < (t:ℝ))
    (hfee : ∀ c, (∫ w : Weight, (w:ℝ) ∂(M.compactColorWeightLaw c : Measure Weight)) = (t:ℝ))
    (hmin : ∀ v ∈ FiniteModel.attainable, (t:ℝ) ≤ max v.1 v.2) :
    ∀ c, ∃ τ : FiniteMeasure Weights, (Compact.triangleMeasure τ).real univ = (t:ℝ) ∧
      TightMarginalData (colorWeightLaw μ color weight c) (Compact.triangleMeasure τ)
        (if c then q else 1) := by
  obtain ⟨G,_,hEdge⟩ := M.exists_weakly_convergent_samples
  have hpos (n : ℕ) : 0 < (n+1)^3 := by positivity
  have hsize : Tendsto (fun n : ℕ => (n+1)^3) atTop atTop :=
    tendsto_atTop_atTop.mpr fun k => ⟨k,fun n hn => hn.trans ((Nat.le_succ n).trans
      (Nat.le_self_pow (by decide : 3 ≠ 0) (n+1)))⟩
  intro c
  obtain ⟨τ,δ,hParts,hT,hZero,hTight⟩ :=
    exists_tight_decomposition_at_finite_floor hpos hsize G M.compactColorWeightLaw hEdge t ht hfee hmin c
  refine ⟨τ,by rw [Compact.triangle_mass,hT],?_⟩
  exact M.tightData_of_compact_decomposition c (M.compactColorWeightLaw c) δ τ
    (M.compactColorWeightLaw_pushforward c) hParts hZero hTight

theorem theta_gt4966_at_balanced_floor {θ : ℝ}
    (M : FeasibleDecoratedModel μ (θ/(1-θ)) color weight) (t : ℝ≥0)
    (ht₀ : baseCost ≤ (t:ℝ)) (ht₁ : (t:ℝ) ≤ 1/10)
    (hfee : ∀ c, (∫ w : Weight, (w:ℝ) ∂(M.compactColorWeightLaw c : Measure Weight)) = (t:ℝ))
    (hmin : ∀ v ∈ FiniteModel.attainable, (t:ℝ) ≤ max v.1 v.2)
    (hV : (∫ x, variance x ∂colorWeightLaw μ color weight false) +
      (∫ x, variance x ∂colorWeightLaw μ color weight true) ≤ 3297/1000000+1/5-2*baseCost) :
    2483/5000 < θ := by
  have ht : 0 < (t:ℝ) := (show 0 < baseCost by norm_num [baseCost]).trans_le ht₀
  have h := M.exists_tight_data_at_balanced_floor t ht hfee hmin
  obtain ⟨τR,hR,R⟩ := h false
  obtain ⟨τB,hB,B⟩ := h true
  exact theta_gt4966 ht₀ ht₁ M R B hR hB hV

theorem theta_gt4982_at_balanced_floor {θ : ℝ}
    (M : FeasibleDecoratedModel μ (θ/(1-θ)) color weight) (t : ℝ≥0)
    (ht₀ : baseCost ≤ (t:ℝ)) (ht₁ : (t:ℝ) ≤ 1/10)
    (hfee : ∀ c, (∫ w : Weight, (w:ℝ) ∂(M.compactColorWeightLaw c : Measure Weight)) = (t:ℝ))
    (hmin : ∀ v ∈ FiniteModel.attainable, (t:ℝ) ≤ max v.1 v.2)
    (hV : (∫ x, variance x ∂colorWeightLaw μ color weight false) +
      (∫ x, variance x ∂colorWeightLaw μ color weight true) ≤ 219/125000+1/5-2*baseCost) :
    2491/5000 < θ := by
  have ht : 0 < (t:ℝ) := (show 0 < baseCost by norm_num [baseCost]).trans_le ht₀
  have h := M.exists_tight_data_at_balanced_floor t ht hfee hmin
  obtain ⟨τR,hR,R⟩ := h false
  obtain ⟨τB,hB,B⟩ := h true
  exact theta_gt4982 ht₀ ht₁ M R B hR hB hV

#print axioms empiricalLaw_eq_lpLaw
#print axioms exists_tight_decomposition_at_finite_floor
#print axioms FeasibleDecoratedModel.exists_tight_data_at_balanced_floor
#print axioms theta_gt4966_at_balanced_floor
#print axioms theta_gt4982_at_balanced_floor

end Jacobson.EffectiveSupport.Sampling

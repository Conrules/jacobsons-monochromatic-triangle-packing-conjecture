import Jacobson.EffectiveSupportFiniteWeakGeometry
import Jacobson.EffectiveSupportGlobalTight

namespace Jacobson.EffectiveSupport.Sampling

open Filter MeasureTheory Set
open Jacobson.WeightLimits
open FiniteCoverStatistics
open scoped Topology NNReal

instance (ν : FiniteMeasure Weight) : IsFiniteMeasure (Compact.edgeMeasure ν) := by
  unfold Compact.edgeMeasure
  infer_instance

/-- The data used by effective support can be obtained entirely from
one balanced weakly convergent sequence of finite covers. -/
structure FiniteFloorSupports (q : ℝ) (t : ℝ≥0) (ν : Bool → FiniteMeasure Weight) where
  order : ℕ → ℕ
  order_pos : ∀ n, 0 < order n
  τR : FiniteMeasure Weights
  τB : FiniteMeasure Weights
  red_tight : TightMarginalData (Compact.edgeMeasure (ν false)) (Compact.triangleMeasure τR) 1
  blue_tight : TightMarginalData (Compact.edgeMeasure (ν true)) (Compact.triangleMeasure τB) q
  red_mass : (Compact.triangleMeasure τR).real univ = (t:ℝ)
  blue_mass : (Compact.triangleMeasure τB).real univ = (t:ℝ)
  samples : CappedSamples q (∫ x, high x ∂Compact.edgeMeasure (ν false))
    (∫ x, high x ∂Compact.edgeMeasure (ν true))
    (∫ x, clipped (1-q) x ∂Compact.edgeMeasure (ν true)) (fun n => Fin (order n))

theorem exists_finiteFloorSupports
    {sz : ℕ → ℕ} (hpos : ∀ n, 0 < sz n) (hsize : Tendsto sz atTop atTop)
    (G : ∀ n, FiniteCover (Fin (sz n))) {q : ℝ} (hq₀ : 1/2 ≤ q) (hq₁ : q < 1)
    (hcap : ∀ d > 0, ∀ᶠ n in atTop, ∀ u v, u ≠ v →
      (G n).color u v = true → (G n).weight u v ≤ q+d)
    (ν : Bool → FiniteMeasure Weight)
    (hν : ∀ c, Tendsto (fun n => empiricalLaw (G n) c) atTop (𝓝 (ν c)))
    (t : ℝ≥0) (ht : 0 < (t:ℝ))
    (hfee : ∀ c, (∫ w : Weight, (w:ℝ) ∂(ν c : Measure Weight)) = (t:ℝ))
    (hmin : ∀ v ∈ FiniteModel.attainable, (t:ℝ) ≤ max v.1 v.2) :
    Nonempty (FiniteFloorSupports q t ν) := by
  let (n : ℕ) : Nonempty (Fin (sz n)) := ⟨⟨0,hpos n⟩⟩
  obtain ⟨φ,⟨samples⟩⟩ := exists_cappedSamples_of_weak G hq₀ hq₁
    (by simpa only [Fintype.card_fin] using hsize) hcap ν hν
  have tight := exists_tight_decomposition_at_finite_floor hpos hsize G ν hν t ht hfee hmin
  obtain ⟨τR,δR,hPartR,hTR,hδR,hTightR⟩ := tight false
  obtain ⟨τB,δB,hPartB,hTB,hδB,hTightB⟩ := tight true
  have hRed := Compact.tightData_of_decomposition (ν false) δR τR
    hPartR hδR hTightR (compact_edge_law_bounded (ν false))
  have hBlue := Compact.tightData_of_decomposition (ν true) δB τB
    hPartB hδB hTightB (weak_blue_law_bounded G (ν true) (hν true) hcap)
  exact ⟨⟨sz ∘ φ,fun n => hpos (φ n),τR,τB,hRed,hBlue,
    by rw [Compact.triangle_mass,hTR],by rw [Compact.triangle_mass,hTB],samples⟩⟩

noncomputable def lawVariance (ν : Bool → FiniteMeasure Weight) : ℝ :=
  (∫ x, variance x ∂Compact.edgeMeasure (ν false)) + (∫ x, variance x ∂Compact.edgeMeasure (ν true))

theorem lawVariance_tendsto {I : Type*} {l : Filter I}
    {ν : I → Bool → FiniteMeasure Weight} {ν₀ : Bool → FiniteMeasure Weight}
    (h : ∀ c, Tendsto (fun n => ν n c) l (𝓝 (ν₀ c))) :
    Tendsto (fun n => lawVariance (ν n)) l (𝓝 (lawVariance ν₀)) := by
  let f : C(Weight,ℝ) := ⟨fun w => variance (w:ℝ), by unfold variance; fun_prop⟩
  have hm : Measurable variance := TightWeights.measurable_variance measurable_id
  have hlim (c : Bool) :
      Tendsto (fun n => ∫ x, variance x ∂Compact.edgeMeasure (ν n c)) l
        (𝓝 (∫ x, variance x ∂Compact.edgeMeasure (ν₀ c))) := by
    simp only [edgeMeasure_integral _ variance hm]
    exact (FiniteMeasure.continuous_integral_continuousMap f).continuousAt.tendsto.comp (h c)
  exact (hlim false).add (hlim true)

theorem FiniteFloorSupports.excludeAt4966 {t : ℝ≥0} {ν : Bool → FiniteMeasure Weight}
    (D : FiniteFloorSupports (2483/2517) t ν)
    (ht₀ : baseCost ≤ (t:ℝ)) (ht₁ : (t:ℝ) ≤ 1/10)
    (hV : lawVariance ν ≤ 3297/1000000+1/5-2*baseCost) : False := by
  let (n : ℕ) : Nonempty (Fin (D.order n)) := ⟨⟨0,D.order_pos n⟩⟩
  exact excludeMarginalAt4966 ht₀ ht₁ hV D.red_tight D.blue_tight D.red_mass D.blue_mass D.samples

theorem FiniteFloorSupports.excludeAt4982 {t : ℝ≥0} {ν : Bool → FiniteMeasure Weight}
    (D : FiniteFloorSupports (2491/2509) t ν)
    (ht₀ : baseCost ≤ (t:ℝ)) (ht₁ : (t:ℝ) ≤ 1/10)
    (hV : lawVariance ν ≤ 219/125000+1/5-2*baseCost) : False := by
  let (n : ℕ) : Nonempty (Fin (D.order n)) := ⟨⟨0,D.order_pos n⟩⟩
  exact excludeMarginalAt4982 ht₀ ht₁ hV D.red_tight D.blue_tight D.red_mass D.blue_mass D.samples

#print axioms exists_finiteFloorSupports
#print axioms FiniteFloorSupports.excludeAt4966
#print axioms FiniteFloorSupports.excludeAt4982

end Jacobson.EffectiveSupport.Sampling

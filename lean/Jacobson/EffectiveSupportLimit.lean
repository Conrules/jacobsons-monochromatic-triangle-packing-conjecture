import Jacobson.EffectiveSupportFiniteGeometry
import Mathlib.Topology.Sequences

namespace Jacobson.EffectiveSupport

open Filter Set
open scoped Topology

section ClosedInequalities

variable {I : Type*} {l : Filter I} [NeBot l]

theorem Geometry.of_tendsto
    {Tn bn Rn Sn sn : I → ℝ} {T b R S s : ℝ}
    (hT : Tendsto Tn l (𝓝 T)) (hb : Tendsto bn l (𝓝 b))
    (hR : Tendsto Rn l (𝓝 R)) (hS : Tendsto Sn l (𝓝 S))
    (hs : Tendsto sn l (𝓝 s))
    (h : ∀ᶠ n in l, Geometry (Tn n) (bn n) (Rn n) (Sn n) (sn n)) :
    Geometry T b R S s := by
  have hrad := hR.sub ((hS.pow 2).div_const 5)
  have hone : Tendsto (fun _ : I => (1:ℝ)) l (𝓝 1) := tendsto_const_nhds
  have hμ := (hone.sub hb).div_const 5
  have hnorm := (hT.sqrt.add (hb.const_mul (√(4/5 : ℝ)))).pow 2
  have hc := hR.add (hnorm.mul hrad).sqrt
  have hsup := ((((hone.sub hb).pow 2).const_mul (2/5)).sub hR).sub ((hS.pow 2).div_const 4)
  exact ⟨ge_of_tendsto hT (h.mono fun _ a => a.T_nonneg),
    ge_of_tendsto hb (h.mono fun _ a => a.b_nonneg),
    le_of_tendsto hb (h.mono fun _ a => a.b_le_one),
    ge_of_tendsto hR (h.mono fun _ a => a.R_nonneg),
    ge_of_tendsto hS (h.mono fun _ a => a.S_nonneg),
    ge_of_tendsto hrad (h.mono fun _ a => a.radicand_nonneg),
    le_of_tendsto_of_tendsto (hμ.mul hS) hc (h.mono fun _ a => a.cauchy),
    le_of_tendsto_of_tendsto hsup hs (h.mono fun _ a => a.support_lower)⟩

theorem GreedyBounds.of_tendsto
    {Tn bn Rn Bn : I → ℝ} {T b R B : ℝ}
    (hT : Tendsto Tn l (𝓝 T)) (hb : Tendsto bn l (𝓝 b))
    (hR : Tendsto Rn l (𝓝 R)) (hB : Tendsto Bn l (𝓝 B))
    (h : ∀ᶠ n in l, GreedyBounds (Tn n) (bn n) (Rn n) (Bn n)) :
    GreedyBounds T b R B := by
  have hSum := (hR.add hB).sub_const (1/5)
  have hbase : Tendsto (fun _ : I => (1/5:ℝ)) l (𝓝 (1/5)) := tendsto_const_nhds
  have hprod := hb.mul (hbase.sub (hT.const_mul (4/5)).sqrt)
  exact ⟨le_of_tendsto_of_tendsto hT hSum (h.mono fun _ a => a.T_bound),
    le_of_tendsto_of_tendsto hprod (hSum.sub hT) (h.mono fun _ a => a.missing_neighbors)⟩

end ClosedInequalities

/-- The five-class inequalities pass from a sequence of genuine finite
covers to the limiting densities. High-edge convergence is an input
about the sampling, so no continuity of its indicator is needed here. -/
theorem effectiveGeometry_of_finite_samples {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    (G : ∀ n, FiniteCover (V n)) {q HR HB s : ℝ}
    (hq₀ : 9/10 ≤ q) (hq₁ : q < 1)
    (hcap : ∀ n (u v : V n), u ≠ v → (G n).color u v = true → (G n).weight u v ≤ q)
    (hloop : Tendsto (fun n => loopDensity (V n)) atTop (𝓝 0))
    (hHR : Tendsto (fun n => (G n).highRedDensity) atTop (𝓝 HR))
    (hHB : Tendsto (fun n => (G n).highBlueDensity) atTop (𝓝 HB))
    (hs : Tendsto (fun n => (G n).supportDensity q) atTop (𝓝 s))
    (hsmall : HR+HB < 1/4) :
    ∃ T b S, Geometry T b HR S s ∧ GreedyBounds T b HR HB := by
  have hSum : Tendsto (fun n => (G n).highRedDensity+(G n).highBlueDensity+loopDensity (V n))
      atTop (𝓝 (HR+HB)) := by
    simpa only [add_zero] using (hHR.add hHB).add hloop
  have hSmallEventually := hSum.eventually_lt tendsto_const_nhds hsmall
  obtain ⟨N,hN⟩ := eventually_atTop.mp hSmallEventually
  let tail (n : ℕ) := N+n
  have hTail : Tendsto tail atTop atTop :=
    (show StrictMono tail from fun _ _ h => Nat.add_lt_add_left h N).tendsto_atTop
  have hSmall (n : ℕ) : (G (tail n)).highRedDensity+(G (tail n)).highBlueDensity+
      loopDensity (V (tail n)) < 1/4 :=
    hN (tail n) (Nat.le_add_right N n)
  let C (n : ℕ) := Classical.choice ((G (tail n)).fiveClasses (hSmall n))
  have hgeom (n : ℕ) : Geometry (C n).imbalance (C n).bad
      ((G (tail n)).highRedDensity+loopDensity (V (tail n))) (C n).redResidual
      ((G (tail n)).supportDensity q) :=
    (C n).supportGeometry hq₀ hq₁ (hcap (tail n))
  have hgreedy (n : ℕ) := (C n).greedyBounds
  let u (n : ℕ) : ℝ × ℝ × ℝ := ((C n).imbalance,(C n).bad,(C n).redResidual)
  let K : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hu (n : ℕ) : u n ∈ K := by
    have hT₁ := (hgreedy n).T_bound
    have hT₂ : (C n).imbalance ≤ 1 := by linarith only [hT₁, hSmall n]
    exact ⟨⟨(hgeom n).T_nonneg,hT₂⟩, ⟨(hgeom n).b_nonneg,(hgeom n).b_le_one⟩,
      (C n).residual_bounds⟩
  obtain ⟨v,_,φ,hφ,hlim⟩ := hK.tendsto_subseq hu
  have hco := hTail.comp hφ.tendsto_atTop
  have hT : Tendsto (fun n => (C (φ n)).imbalance) atTop (𝓝 v.1) := by
    simpa only [u, Function.comp_apply] using hlim.fst_nhds
  have hb : Tendsto (fun n => (C (φ n)).bad) atTop (𝓝 v.2.1) := by
    simpa only [u, Function.comp_apply] using hlim.snd_nhds.fst_nhds
  have hS : Tendsto (fun n => (C (φ n)).redResidual) atTop (𝓝 v.2.2) := by
    simpa only [u, Function.comp_apply] using hlim.snd_nhds.snd_nhds
  have hR₀ : Tendsto (fun n => (G (tail (φ n))).highRedDensity) atTop (𝓝 HR) := hHR.comp hco
  have hRloop : Tendsto (fun n => (G n).highRedDensity+loopDensity (V n)) atTop (𝓝 HR) := by
    simpa only [add_zero] using hHR.add hloop
  have hBloop : Tendsto (fun n => (G n).highBlueDensity+loopDensity (V n)) atTop (𝓝 HB) := by
    simpa only [add_zero] using hHB.add hloop
  have hRt : Tendsto (fun n => (G (tail (φ n))).highRedDensity+loopDensity (V (tail (φ n))))
      atTop (𝓝 HR) := hRloop.comp hco
  have hBt : Tendsto (fun n => (G (tail (φ n))).highBlueDensity+loopDensity (V (tail (φ n))))
      atTop (𝓝 HB) := hBloop.comp hco
  exact ⟨v.1,v.2.1,v.2.2,
    Geometry.of_tendsto hT hb hRt hS (hs.comp hco)
      (Eventually.of_forall fun n => hgeom (φ n)),
    GreedyBounds.of_tendsto hT hb hR₀ hBt
      (Eventually.of_forall fun n => hgreedy (φ n))⟩

#print axioms Geometry.of_tendsto
#print axioms GreedyBounds.of_tendsto
#print axioms effectiveGeometry_of_finite_samples

end Jacobson.EffectiveSupport


import Jacobson.EffectiveSupportFiniteRootGeometricCosts
import Jacobson.FiniteBlowupTemplate

/-! Validate the geometry rows for the padded version of an actual finite
strict counterexample, using the same coloring for its fractional cover. -/
namespace Jacobson.FiniteModel

open Pentagon

variable {V : Type} [Fintype V] [DecidableEq V]

theorem padded_direct_geometry (M : FiniteModel V)
    (pack : Blowup.NearTemplatePacking (53/10000) (505/10000000))
    (hCheap : ∀ c, M.fee c < 1/10)
    (s : Color → ℝ) (hs : ∀ c, s c ∈ Set.Icc (0:ℝ) 1)
    (hPadded : ∀ c, (M.pad s hs).fee c = 1/10)
    (r : PentagonRoots (M.pad s hs)) :
    101 ≤ 1200000*r.badMass+634200*r.meanGoodRest := by
  by_contra! h
  have hSum : (M.pad s hs).fee .red+(M.pad s hs).fee .blue ≤ 1/5 := by
    rw [hPadded .red,hPadded .blue]
    norm_num
  obtain ⟨label,hmass,hwrong⟩ := r.exists_local_partition_of_small_root_charge hSum h
  simp only [pad_partMass] at hmass
  simp only [pad_wrongCrossMass] at hwrong
  have hc := Blowup.fee_ge_of_weighted_template M label pack hmass hwrong
  exact (max_lt (hCheap .red) (hCheap .blue)).not_ge hc

theorem padded_all_geometric_rows (M : FiniteModel V)
    (pack : Blowup.NearTemplatePacking (53/10000) (505/10000000))
    (hCheap : ∀ c, M.fee c < 1/10)
    (s : Color → ℝ) (hs : ∀ c, s c ∈ Set.Icc (0:ℝ) 1)
    (hPadded : ∀ c, (M.pad s hs).fee c = 1/10)
    (r : PentagonRoots (M.pad s hs)) :
    101 ≤ 1200000*r.badMass+634200*r.meanGoodRest ∧
    2*(1268400+101)-(1268400+101)*r.weightSum-2*1268400*r.meanAttachment ≤ 0 ∧
    5*(2*(1268400+101)-(1268400+101)*r.weightSum-2*1268400*r.meanAttachment)+
      2*(1268400+101)*r.conflictWeight ≤ 0 := by
  have h := M.padded_direct_geometry pack hCheap s hs hPadded r
  exact ⟨h,r.normalized_geometry_rows h⟩

end Jacobson.FiniteModel


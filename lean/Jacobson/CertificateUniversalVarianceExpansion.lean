import Jacobson.CertificateUniversalVarianceExpansionChecks
import Jacobson.CertificateUniversalVarianceReduction
import Jacobson.CertificateUniversalVarianceFeeSemantics
import Jacobson.CertificateRootedBlockSemantics

/-! The exact universal variance residual, including all eight cubic
blocks, on the actual moment table of a finite cover. -/
namespace Jacobson.Certificate.UniversalVariance

open Flags Orbits Local Sampling Relabeling MeasureTheory

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

private def localRows : List RawHost := LocalRows.rows.map CompressedHost.rawHost

private theorem total_align :
    quadraticComponents.map HostComponents.total = rawHosts.toList.take 156 := by rfl

private theorem objective_align : quadraticComponents.map HostComponents.objective =
    UniversalLower.hostCatalogue.masks.map objectiveRow := by rfl

private theorem fee_align :
    quadraticComponents.map HostComponents.fee = SourceRows.feeRows := by rfl

private theorem projected_align :
    quadraticComponents.map HostComponents.projected = ProjectedRows.rawRows := by rfl

private theorem local_align :
    quadraticComponents.map HostComponents.localTerm = localRows.take 156 := by rfl

private theorem rooted_align :
    quadraticComponents.map HostComponents.rooted = rootedRows := by rfl

private theorem turan_align : quadraticComponents.map HostComponents.globalTerm =
    UniversalLower.hostCatalogue.masks.map turanRow := by rfl

private theorem cubic_align :
    rawHosts.toList.drop 156 = localRows.drop 156 := by rfl

private theorem masks_align : rootedRows.map RawHost.mask = UniversalLower.hostCatalogue.masks := by
  decide

private theorem representatives_align :
    maps.map GroupMap.mask = UniversalLower.maps.map GroupMap.mask := by decide

private theorem raw_value_split (rows : List RawHost) (value : MomentFunction) :
    (rows.map fun r => r.rawValue value).sum =
      ((rows.take 156).map fun r => r.rawValue value).sum +
        ((rows.drop 156).map fun r => r.rawValue value).sum := by
  have h := congrArg (fun xs : List RawHost => (xs.map fun r => r.rawValue value).sum)
    (List.take_append_drop 156 rows)
  simp only [List.map_append,List.sum_append] at h
  exact h.symm

/-- Every raw coefficient of the source residual has been assigned to its
objective, fee, projected, local, rooted or global contribution. -/
theorem exact_decomposition (value : MomentFunction) :
    (rawHosts.toList.map fun r => r.rawValue value).sum =
      ((UniversalLower.hostCatalogue.masks.map objectiveRow).map fun r => r.rawValue value).sum +
      (SourceRows.feeRows.map fun r => r.rawValue value).sum +
      (ProjectedRows.rawRows.map fun r => r.rawValue value).sum +
      (localRows.map fun r => r.rawValue value).sum +
      (rootedRows.map fun r => r.rawValue value).sum +
      ((UniversalLower.hostCatalogue.masks.map turanRow).map fun r => r.rawValue value).sum := by
  have HQ := evaluate_host_components quadraticComponents quadraticComponents_checked value
  have field (part : HostComponents → RawHost) (rows : List RawHost)
      (h : quadraticComponents.map part = rows) :
      (quadraticComponents.map fun c => (part c).rawValue value).sum =
        (rows.map fun r => r.rawValue value).sum := by
    simpa only [List.map_map, Function.comp_def] using
      congrArg (fun xs : List RawHost => (xs.map fun r => r.rawValue value).sum) h
  rw [field _ _ total_align, field _ _ objective_align, field _ _ fee_align,
    field _ _ projected_align, field _ _ local_align, field _ _ rooted_align, field _ _ turan_align] at HQ
  rw [raw_value_split rawHosts.toList value, HQ, cubic_align, raw_value_split localRows value]
  ring

/-- The unchecked arithmetic bridge is precisely equality with the rooted
polynomial in all 156 quadratic source blocks. -/
def RootedValuesMatch (families : List Family) : Prop :=
  ∀ host ∈ rootedRows, ∀ w : ℕ → ℝ,
    polynomialValue w (rawHostPolynomial host) =
      polynomialValue w (rootedHostPolynomial families host.mask)

theorem variance_lt_of_rooted_source (families : List Family)
    (hValid : ∀ family ∈ families, family.factor.usesRootOnly family.scheme.size ∧
      FactorSound family.scheme family.rootMask family.factor ∧
      ∀ vector, 0 ≤ PackedGram.matrixValue family.dimension family.values.toList vector)
    (hValues : RootedValuesMatch families)
    {V : Type} [Fintype V] (M : FiniteModel V) (hFees : ∀ c, M.fee c = 1/10) :
    M.weightVariance < (3297:ℝ)/1000000 := by
  letI : MeasurableSpace V := ⊤
  letI : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  haveI : Nonempty V := by
    by_contra hn
    letI : IsEmpty V := not_nonempty_iff.mp hn
    have ht := M.vertexMass_total
    simp at ht
  let v := coordinateMoment (classMoment M.sampler M.seedMeasure)
  let L := (localRows.map fun r => r.rawValue v).sum
  let R := (rootedRows.map fun r => r.rawValue v).sum
  let T := ((UniversalLower.hostCatalogue.masks.map turanRow).map fun r => r.rawValue v).sum
  have hSupport := classMoment_supportsFeasible M.sampler M.seedMeasure
    (model_mask_feasible M.sampler_feasible)
    (model_mask_feasible (Cost.UniversalLower.swap_feasible M.sampler_feasible))
  have hLocal : L ≤ 0 := LocalRows.rows_nonpositive v hSupport
  have hRoot : R ≤ 0 := rootedBlocks_actual_nonpositive_of_psd M UniversalLower.hostCatalogue
    rootedRows families masks_align hValid hValues
  apply variance_lt_of_actual_expansion M hFees maps maps_orbit representatives_align
    (L + R + T) (add_nonpos (add_nonpos hLocal hRoot) (actual_turan_nonpositive M hFees))
  dsimp only
  rw [evaluate_eq_raw _ (UniversalLower.actual_invariant M.sampler_feasible),
    exact_decomposition, SourceRows.actual_variance_fee_zero M hFees,
    SourceRows.actual_fee_polynomial_zero M hFees, ProjectedRows.projected_raw_actual M]
  simp only [List.map_map, Function.comp_def, add_zero, add_assoc, v, L, R, T]

#print axioms exact_decomposition
#print axioms variance_lt_of_rooted_source

end Jacobson.Certificate.UniversalVariance

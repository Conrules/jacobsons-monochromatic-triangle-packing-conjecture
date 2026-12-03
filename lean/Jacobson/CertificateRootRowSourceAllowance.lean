import Jacobson.CertificateRootRowTolerance
import Jacobson.CertificateRootedBlockSemantics
import Jacobson.EffectiveSupportOrbitMass

namespace Jacobson.Certificate.RootRowTolerance

open Flags Orbits Local Sampling Relabeling MeasureTheory

private theorem masks_of_rows {d k budget : Int} {xs ys : List RawHost}
    (h : List.Forall₂ (fun a b => rowCheck d k budget a b = true) xs ys) :
    xs.map RawHost.mask = ys.map RawHost.mask := by
  induction h with
  | nil => rfl
  | cons chk _ ih =>
    obtain ⟨data, _⟩ := Bool.and_eq_true_iff.mp chk
    obtain ⟨_, shape⟩ := Bool.and_eq_true_iff.mp data
    obtain ⟨mask, _⟩ := Bool.and_eq_true_iff.mp shape
    simp only [List.map_cons, beq_iff_eq.mp mask, ih]

/-- A paired host charge and a positive semidefinite flag witness give an
upper error for the original rooted rows on the very same finite model. -/
theorem actual_allowance {V : Type} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (M : FiniteModel V) (cat : CompleteHostCatalogue)
    {d k budget : Int} (hd : 0 < d) (hk : 0 ≤ k) (error : ℝ)
    (price : (budget : ℝ) ≤ (d : ℝ)*((k : ℝ)*error))
    (xs ys : List RawHost) (fx : List Family)
    (masks : xs.map RawHost.mask = cat.masks)
    (paired : List.Forall₂ (fun a b => rowCheck d k budget a b = true) xs ys)
    (valid : ∀ f ∈ fx, f.factor.usesRootOnly f.scheme.size ∧
      FactorSound f.scheme f.rootMask f.factor ∧
      ∀ u, 0 ≤ PackedGram.matrixValue f.dimension f.values.toList u)
    (evals : ∀ h ∈ ys, ∀ w : Nat → ℝ, polynomialValue w (rawHostPolynomial h) =
      polynomialValue w (rootedHostPolynomial fx h.mask)) :
    let v := coordinateMoment (classMoment M.sampler M.seedMeasure)
    (xs.map fun r => r.rawValue v).sum ≤ (k : ℝ)*error := by
  let v := coordinateMoment (classMoment M.sampler M.seedMeasure)
  have hv : Box v := fun m mon => classMoment_box M.sampler M.seedMeasure
    (graphOfMask m) (mon.map edgeAt)
  have h := sum_bound paired v hv
  have yMasks := (masks_of_rows paired).symm.trans masks
  have sign := rootedBlocks_actual_nonpositive_of_psd M cat ys fx yMasks valid evals
  have total : (xs.map fun h => v ⟨h.mask,[]⟩).sum = 1 := by
    change (xs.map ((fun m => v ⟨m,[]⟩) ∘ RawHost.mask)).sum = 1
    rw [← List.map_map,masks]
    exact class_mass_total M.sampler_feasible cat
  rw [total,mul_one] at h
  change (ys.map fun r => r.rawValue v).sum ≤ 0 at sign
  have nonpos := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (k : ℝ) by exact_mod_cast hk) sign
  have bounded := h.trans ((add_le_add nonpos le_rfl).trans_eq (zero_add _))
  change (xs.map fun r => r.rawValue v).sum ≤ (k : ℝ)*error
  by_contra! larger
  have strict := mul_lt_mul_of_pos_left larger (show 0 < (d : ℝ) by exact_mod_cast hd)
  exact (not_lt_of_ge (bounded.trans price)) strict

#print axioms actual_allowance

end Jacobson.Certificate.RootRowTolerance


import Jacobson.CertificateRootedReconstruction
import Jacobson.CertificateUniversalLowerAssembly
import Jacobson.CertificateAlternative
import Jacobson.ExtremalValue

/-! Actual finite bounds from the exact six-point lower certificate. -/
namespace Jacobson.Certificate.UniversalLower

set_option Elab.async false
set_option maxHeartbeats 1000000

open Sampling MeasureTheory Orbits Local Relabeling CertificateAlternative

theorem no_model_at_target_of_values (hroot : RootedValuesMatch)
    {V : Type} [Fintype V] (M : FiniteModel V) (hfee : ∀ c, M.fee c = target) : False := by
  let : MeasurableSpace V := ⊤
  let : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  have : Nonempty V := by
    by_contra hn
    let : IsEmpty V := not_nonempty_iff.mp hn
    have h := M.vertexMass_total
    simp at h
  have feasible := M.sampler_feasible
  have hK := model_mask_feasible feasible
  have hSwap := model_mask_feasible (Cost.UniversalLower.swap_feasible feasible)
  have hs := classMoment_supportsFeasible M.sampler M.seedMeasure hK hSwap
  have hfee' (c : Bool) := (M.sampler_edge_fee c).trans (hfee _)
  have fee0 := feeBlocks_actual_zero feasible hfee' .of_finite .of_finite
  have hroot0 := rootedBlocks_actual_nonpositive_of_values hroot M
  exact incompatible_moments _ (actual_invariant feasible) (actual_box M.sampler M.seedMeasure)
    hs (group_positive feasible) fee0 hroot0

theorem finite_model_lower_of_values (hroot : RootedValuesMatch)
    {V : Type} [Fintype V] (M : FiniteModel V) :
    target < max (M.fee .red) (M.fee .blue) := by
  by_contra! h
  have lo (c : Color) : M.fee c ≤ target := by
    cases c
    · exact (le_max_left ..).trans h
    · exact (le_max_right ..).trans h
  obtain ⟨s,hs,he⟩ := M.exists_joint_padding lo (show target ≤ 1/6 by norm_num [target])
  exact no_model_at_target_of_values hroot (M.pad s hs) he

theorem fee_closure_lower_of_values (hroot : RootedValuesMatch) :
    ∀ v ∈ closure FiniteModel.attainable, target ≤ max v.1 v.2 := by
  apply closure_minimal _ (isClosed_le continuous_const (continuous_fst.max continuous_snd))
  rintro _ ⟨V,_,M,rfl⟩
  exact (finite_model_lower_of_values hroot M).le

theorem finite_fractional_lower_of_values (hroot : RootedValuesMatch) {n : ℕ}
    (hn : 0 < n) (χ : Coloring (Fin n)) : PackAt n χ target := by
  rcases packing_or_joint_padding hn χ target (show target ≤ 1/6 by norm_num [target]) with hit | obstruction
  · exact hit
  · obtain ⟨C,_,s,hs,hfees⟩ := obstruction
    exact (no_model_at_target_of_values hroot ((FiniteEmbedding.ofCovers hn C).pad s hs) hfees).elim


theorem no_model_at_target_of_checked (hroot : RootedCoefficientsMatch)
    {V : Type} [Fintype V] (M : FiniteModel V) (hfee : ∀ c, M.fee c = target) : False :=
  no_model_at_target_of_values hroot.valuesMatch M hfee

theorem finite_model_lower_of_checked (hroot : RootedCoefficientsMatch)
    {V : Type} [Fintype V] (M : FiniteModel V) :
    target < max (M.fee Color.red) (M.fee Color.blue) :=
  finite_model_lower_of_values hroot.valuesMatch M

theorem fee_closure_lower_of_checked (hroot : RootedCoefficientsMatch) :
    ∀ v ∈ closure FiniteModel.attainable, target ≤ max v.1 v.2 :=
  fee_closure_lower_of_values hroot.valuesMatch

theorem finite_fractional_lower_of_checked (hroot : RootedCoefficientsMatch) {n : ℕ}
    (hn : 0 < n) (χ : Coloring (Fin n)) : PackAt n χ target :=
  finite_fractional_lower_of_values hroot.valuesMatch hn χ

end Jacobson.Certificate.UniversalLower

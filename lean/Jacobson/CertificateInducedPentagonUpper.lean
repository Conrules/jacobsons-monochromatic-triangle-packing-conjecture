import Jacobson.CertificateInducedPentagonGrams
import Jacobson.CertificateInducedPentagonMixedRows
import Jacobson.CertificateInducedPentagonSound

/-! The unrestricted induced pentagon upper bound required by the
Jacobson global reduction. The inequality holds for sampling with replacement. -/
namespace Jacobson.Certificate.InducedPentagon

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem finite_density_upper {V : Type} [Fintype V] [Nonempty V]
    (color : V → V → Color) (hsym : ∀ x y, color x y = color y x) :
    Pentagon.finiteInducedDensity color ≤ (2773142268 : ℝ)/72000000000 := by
  simpa [certificate, show (720 : ℝ)*100000000 = 72000000000 by norm_num] using
    finite_density_le certificate mixedCatalogue rows_checked_from_pure grams_checked color hsym

theorem inducibility_upper :
    Pentagon.FiniteInducibilityBound ((2773142268 : ℝ)/72000000000) := by
  intro ε hε
  refine ⟨1, ?_⟩
  intro V _ hV color hsym
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact (finite_density_upper color hsym).trans (le_add_of_nonneg_right hε.le)

theorem inducibility_upper_0387 :
    Pentagon.FiniteInducibilityBound ((387 : ℝ)/10000) := by
  intro ε hε
  obtain ⟨N,hN⟩ := inducibility_upper ε hε
  refine ⟨N, fun V _ hV color hsym => (hN V hV color hsym).trans ?_⟩
  norm_num

#print axioms finite_density_upper
#print axioms inducibility_upper
#print axioms inducibility_upper_0387

end Jacobson.Certificate.InducedPentagon

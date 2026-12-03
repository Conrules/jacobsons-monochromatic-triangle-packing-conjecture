import Jacobson.CertificateActiveIndexKernel
import Jacobson.CertificateActiveStateSound
import Jacobson.CertificateAttachmentIndexSound

namespace Jacobson.Certificate.RootNumerics.ActiveIndex

private theorem merged (w : Nat → ℝ) (p : Polynomial) :
    polynomialValue w (mergeAdjacent p) = polynomialValue w p := by
  induction p with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨m,c⟩
    rw [mergeAdjacent]
    cases h : mergeAdjacent rest with
    | nil =>
      rw [h] at ih
      simp only [polynomialValue_cons,polynomialValue_nil] at ih ⊢
      rw [← ih]
    | cons t ts =>
      rcases t with ⟨n,d⟩
      rw [h] at ih
      by_cases eq : m = n
      · subst n
        simp only [beq_self_eq_true, ↓reduceIte, polynomialValue_cons, Int.cast_add] at ih ⊢
        rw [← ih]
        ring
      · have different := beq_eq_false_iff_ne.mpr eq
        simp only [different,Bool.false_eq_true, ↓reduceIte, polynomialValue_cons] at ih ⊢
        rw [← ih]

/-- Certify a single rooted cell, including one chosen as an orbit representative. -/
theorem cell_value {g : Group} {ids order : List Nat} {e : Entry} {p : Polynomial} {l r : Nat}
    (zero : ∀ i ∈ g.families.map Prod.snd, ids.contains i = false → e i = fun _ _ => 0)
    (reorders : order.Perm (List.range order.length))
    (checked : cell order p (raw g ids e l r) = true) (w : Nat → ℝ) :
    polynomialValue w p = polynomialValue w (g.atCodes e l r) := by
  obtain ⟨size,eq⟩ := Bool.and_eq_true_iff.mp checked
  have hp := gatherMoveTerms_perm order _ reorders (beq_iff_eq.mp size)
  rw [← beq_iff_eq.mp eq, polynomialValue_removeZeros, merged]
  exact (hp.map _).sum_eq.trans (ActiveState.restricted_atCodes g ids e zero _ _ w)

/-- The permutation may be chosen externally. Checking that it exhausts the
raw terms and that the adjacent coefficient sums equal the frozen cell
proves evaluation against every real weight function. -/
theorem values {g : Group} {ids order : List Nat} {e : Entry} {window : StateWindow}
    (zero : ∀ i ∈ g.families.map Prod.snd, ids.contains i = false → e i = fun _ _ => 0)
    (reorders : order.Perm (List.range order.length))
    (checked : check ids order g window e = true) : window.ValuesCorrect g e := by
  intro l hl r hr w
  have left := List.all_eq_true.mp checked l (List.mem_range.mpr hl)
  exact cell_value zero reorders (List.all_eq_true.mp left r (List.mem_range.mpr hr)) w

#print axioms cell_value
#print axioms values
end Jacobson.Certificate.RootNumerics.ActiveIndex

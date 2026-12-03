import Jacobson.CertificatePackedGramPSD

/-! Build a flag family directly from a numerical entry function. A checked
positive multiple of a previously certified Gram matrix can be added to a
newly checked positive semidefinite residual. -/
namespace Jacobson.Certificate.PackedGram

open scoped BigOperators

def entryCoefficients (dimension : Nat) (entry : Nat → Nat → Int) : List Int :=
  List.ofFn fun k : Fin (dimension * dimension) =>
    entry (k.val % dimension) (k.val / dimension)

theorem entryCoefficients_get (dimension : Nat) (entry : Nat → Nat → Int) (i j : Fin dimension) :
    (entryCoefficients dimension entry)[dimension * j.val + i.val]?.getD 0 = entry i.val j.val := by
  have index : dimension * j.val + i.val < dimension * dimension := by
    calc
      dimension * j.val + i.val < dimension * j.val + dimension :=
        Nat.add_lt_add_left i.isLt _
      _ = dimension * (j.val + 1) := (Nat.mul_succ _ _).symm
      _ ≤ dimension * dimension := Nat.mul_le_mul_left _ j.isLt
  have inside : dimension * j.val + i.val < (entryCoefficients dimension entry).length := by
    simpa only [entryCoefficients, List.length_ofFn] using index
  rw [List.getElem?_eq_getElem inside, Option.getD_some]
  simp only [entryCoefficients, List.getElem_ofFn]
  have hmod : (dimension * j.val + i.val) % dimension = i.val := by
    rw [Nat.add_mod]
    simp [Nat.mod_eq_of_lt i.isLt]
  rw [hmod, Nat.mul_add_div (Nat.zero_lt_of_lt i.isLt), Nat.div_eq_of_lt i.isLt, Nat.add_zero]

theorem entryCoefficients_value (dimension scale : Nat) (base residual : List Int)
    (entry : Nat → Nat → Int)
    (checked : ∀ i j : Fin dimension, entry i.val j.val =
      (scale : Int) * base[dimension * j.val + i.val]?.getD 0 +
        residual[dimension * j.val + i.val]?.getD 0)
    (vector : Fin dimension → ℝ) :
    matrixValue dimension (entryCoefficients dimension entry) vector =
      (scale : ℝ) * matrixValue dimension base vector + matrixValue dimension residual vector := by
  unfold matrixValue
  calc
    _ = ∑ j : Fin dimension, ∑ i : Fin dimension,
      ((scale : ℝ) * ((base[dimension * j.val + i.val]?.getD 0 : ℝ) * vector i * vector j) +
        (residual[dimension * j.val + i.val]?.getD 0 : ℝ) * vector i * vector j) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [entryCoefficients_get, checked i j]
      push_cast
      ring
    _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]

theorem entryCoefficients_psd (dimension scale : Nat) (base residual : List Int)
    (entry : Nat → Nat → Int)
    (checked : ∀ i j : Fin dimension, entry i.val j.val =
      (scale : Int) * base[dimension * j.val + i.val]?.getD 0 +
        residual[dimension * j.val + i.val]?.getD 0)
    (base_psd : ∀ v, 0 ≤ matrixValue dimension base v)
    (residual_psd : ∀ v, 0 ≤ matrixValue dimension residual v)
    (vector : Fin dimension → ℝ) : 0 ≤ matrixValue dimension (entryCoefficients dimension entry) vector := by
  rw [entryCoefficients_value dimension scale base residual entry checked]
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg scale) (base_psd vector)) (residual_psd vector)

end Jacobson.Certificate.PackedGram

import Jacobson.CertificateDirectCosetSound

namespace Jacobson.Certificate.RootNumerics.DirectCoset
open Flags Orbits Local PoseCompression AttachmentPoses

theorem root_sum (lookups : List FamilyLookup) (data : List Family) (groups : List Group)
    (t0 t2 t4 : List StateTable) (entry : Entry)
    (data_eq : data = lookups.map (fun f => f.family.numerics))
    (entry_eq : ∀ g f, lookups[g]? = some f → ∀ i j : Fin f.family.dimension,
      entry g i.val j.val = f.entry i j)
    (cover : (groups.flatMap Group.families).Perm data.zipIdx)
    (correct : List.Forall₂ (fun g t => g.Shape ∧ t.Correct g entry) groups (t0 ++ t2 ++ t4))
    (limit : Int) (pos : 0 ≤ limit) (bounded : tablesBounded (t0 ++ t2 ++ t4) limit = true)
    (inv0 : ∀ h ∈ subgroup0, Symmetric t0 h) (inv2 : ∀ h ∈ subgroup2, Symmetric t2 h)
    (inv4 : ∀ h ∈ subgroup4, Symmetric t4 h) (mask : Nat) (w : Nat → ℝ) :
    compressedValue t0 t2 t4 mask w = polynomialValue w (rootedHostPolynomial (lookups.map FamilyLookup.family) mask) := by
  rw [full _ _ _ limit pos bounded inv0 inv2 inv4, polynomialValue_flatMap]
  have pose (p : Array Nat) : polynomialValue w (tableAtPose (t0 ++ t2 ++ t4) mask p) =
      polynomialValue w (rootedWithEdges lookups mask p) := by
    rw [tableAtPose_value data groups (t0 ++ t2 ++ t4) entry cover correct,
      numerics_atPose_eq lookups data entry data_eq entry_eq]
  simp only [pose]
  exact rootedWithEdges_value lookups mask w

theorem checked_rows (fx : List Flags.Family) (t0 t2 t4 : List StateTable)
    (bits : Nat) (limit : Int) (pos : 0 ≤ limit) (bounded : tablesBounded (t0 ++ t2 ++ t4) limit = true)
    (realized : ∀ m w, compressedValue t0 t2 t4 m w = polynomialValue w (rootedHostPolynomial fx m))
    (rows : List RawHost)
    (checks : rows.all (fun r => check bits t0 t2 t4 limit r.mask (rawHostPolynomial r)) = true) :
    CheckedRootRows fx rows := by
  induction rows with
  | nil => exact .nil
  | cons r rs ih =>
    obtain ⟨h,ht⟩ := Bool.and_eq_true_iff.mp checks
    exact .cons (fun w => (value bits t0 t2 t4 limit pos bounded r.mask (rawHostPolynomial r) h w).trans
      (realized r.mask w)) (ih ht)

#print axioms root_sum
#print axioms checked_rows
end Jacobson.Certificate.RootNumerics.DirectCoset

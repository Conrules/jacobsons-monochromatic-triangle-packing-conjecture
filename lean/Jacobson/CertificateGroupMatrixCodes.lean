import Jacobson.CertificateFlagStateSymmetry

namespace Jacobson.Certificate.RootNumerics.FeatureSymmetry

/-- The symmetry check depends on a member's matrix index and dimension.
Projecting to these two naturals avoids dependent elimination over its full scheme. -/
theorem symmetricEntries_of_codes (g : Group) (entry : Entry) (codes : List (Nat × Nat))
    (identified : g.families.map (fun x => (x.2, x.1.dim)) = codes)
    (checked : ∀ c ∈ codes, ∀ i < c.2, ∀ j < c.2, entry c.1 i j = entry c.1 j i) :
    symmetricEntries g entry := by
  intro x member
  apply checked (x.2, x.1.dim)
  rw [← identified]
  exact List.mem_map.mpr ⟨x, member, rfl⟩

end Jacobson.Certificate.RootNumerics.FeatureSymmetry

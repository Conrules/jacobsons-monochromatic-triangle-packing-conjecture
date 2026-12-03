import Jacobson.CertificateRootedStateComparisonSound

namespace Jacobson.Certificate.RootNumerics

theorem StateTable.Correct.congr_entry {group : Group} {table : StateTable} {a b : Entry}
    (checked : table.Correct group a) (same : ∀ g ∈ group.families.map Prod.snd, a g = b g) :
    table.Correct group b := by
  refine ⟨checked.1, checked.2.1, ?_⟩
  intro l hl r hr w
  rw [← Group.atCodes_congr_entry (group := group) same]
  exact checked.2.2 l hl r hr w

end Jacobson.Certificate.RootNumerics

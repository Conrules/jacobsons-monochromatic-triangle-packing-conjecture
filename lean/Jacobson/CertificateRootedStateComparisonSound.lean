import Jacobson.CertificateRootedStateComparison
import Jacobson.CertificateRootedStateSemantics
import Jacobson.CertificatePackedPolynomial

namespace Jacobson.Certificate.RootNumerics

theorem StateWindow.values_of_packed {bits : Nat} {group : Group} {window : StateWindow}
    {entry : Entry} (checked : checkWindowPacked bits group window entry = true) :
    window.ValuesCorrect group entry := by
  intro i hi j hj w
  have row := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  have cell := List.all_eq_true.mp row j (List.mem_range.mpr hj)
  exact PackedPolynomial.sound bits _ _ w cell

/-- Each group accesses only the matrices listed in its own family inventory. -/
theorem Group.atCodes_congr_entry {group : Group} {a b : Entry}
    (same : ∀ g ∈ group.families.map Prod.snd, a g = b g) (l r : Nat) :
    group.atCodes a l r = group.atCodes b l r := by
  unfold Group.atCodes
  apply List.flatMap_congr
  rintro ⟨f, g⟩ hg
  change f.orientAt (a g) group.rootMask l r = f.orientAt (b g) group.rootMask l r
  rw [same g (List.mem_map.mpr ⟨(f, g), hg, rfl⟩)]

theorem StateWindow.ValuesCorrect.congr_entry {group : Group} {window : StateWindow}
    {a b : Entry} (checked : window.ValuesCorrect group a)
    (same : ∀ g ∈ group.families.map Prod.snd, a g = b g) :
    window.ValuesCorrect group b := by
  intro i hi j hj w
  rw [← Group.atCodes_congr_entry (group := group) same]
  exact checked i hi j hj w

end Jacobson.Certificate.RootNumerics

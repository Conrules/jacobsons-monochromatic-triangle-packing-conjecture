
import Jacobson.CertificateRootedStateSemantics
import Jacobson.CertificateUniversalLowerRootGroups
import Jacobson.CertificateUniversalLowerRooted

namespace Jacobson.Certificate.UniversalLower.NumericalData

open RootNumerics Flags Orbits

set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

theorem metadata_exact :
    families = rootedFamilies.map (fun f => f.numerics) := by
  decide +kernel

private def groupShape (g : RootNumerics.Group) : Bool :=
  g.families.all fun f => decide (f.1.layout = g.layout ∧ f.1.rootMask = g.rootMask)

private theorem group_shapes_checked : groups.all groupShape = true := by
  decide +kernel

theorem group_shapes (g : RootNumerics.Group) (hg : g ∈ groups) : g.Shape := by
  intro f hf
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp group_shapes_checked g hg) f hf)

private theorem sorted_groups_exact :
    radixSortBy Prod.snd 7 (groups.flatMap RootNumerics.Group.families) =
      radixSortBy Prod.snd 7 families.zipIdx := by
  decide +kernel

theorem group_coverage : (groups.flatMap RootNumerics.Group.families).Perm families.zipIdx := by
  apply (radixSortBy_perm Prod.snd 7 _).symm.trans
  rw [sorted_groups_exact]
  exact radixSortBy_perm Prod.snd 7 _

end Jacobson.Certificate.UniversalLower.NumericalData



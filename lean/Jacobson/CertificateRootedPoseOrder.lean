import Jacobson.CertificateOrbits

/-! Turn a checked permutation of positions into a permutation of a list of poses. -/
namespace Jacobson.Certificate.RootNumerics.PoseOrder

theorem indexedList_perm {α : Type} (poses : List α) (order : List Nat) (fallback : α)
    (h : order.Perm (List.range poses.length)) :
    (order.map (fun i => poses.toArray[i]?.getD fallback)).Perm poses := by
  have all : ((List.range poses.length).map fun i => poses.toArray[i]?.getD fallback) = poses := by
    have exactMap := @Orbits.map_range_getD α ⟨fallback⟩ poses.toArray
    change ((List.range poses.toArray.size).map
      fun i => poses.toArray[i]?.getD fallback) = poses.toArray.toList at exactMap
    simpa using exactMap
  simpa only [all] using h.map (fun i => poses.toArray[i]?.getD fallback)

end Jacobson.Certificate.RootNumerics.PoseOrder

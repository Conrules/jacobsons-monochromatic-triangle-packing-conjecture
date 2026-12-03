import Jacobson.CertificateUniversalVarianceRootGroups
import Mathlib.Data.List.Perm.Basic

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def orderedIDs : List (Fin NumericalData.families.length) := [⟨0, by decide⟩,⟨14, by decide⟩,⟨1, by decide⟩,⟨15, by decide⟩,⟨16, by decide⟩,⟨17, by decide⟩,⟨2, by decide⟩,⟨18, by decide⟩,⟨19, by decide⟩,⟨20, by decide⟩,⟨3, by decide⟩,⟨21, by decide⟩,⟨22, by decide⟩,⟨23, by decide⟩,⟨24, by decide⟩,⟨25, by decide⟩,⟨26, by decide⟩,⟨27, by decide⟩,⟨4, by decide⟩,⟨28, by decide⟩,⟨29, by decide⟩,⟨30, by decide⟩,⟨31, by decide⟩,⟨32, by decide⟩,⟨33, by decide⟩,⟨34, by decide⟩,⟨35, by decide⟩,⟨36, by decide⟩,⟨37, by decide⟩,⟨38, by decide⟩,⟨39, by decide⟩,⟨5, by decide⟩,⟨40, by decide⟩,⟨41, by decide⟩,⟨42, by decide⟩,⟨43, by decide⟩,⟨44, by decide⟩,⟨45, by decide⟩,⟨46, by decide⟩,⟨47, by decide⟩,⟨48, by decide⟩,⟨49, by decide⟩,⟨50, by decide⟩,⟨51, by decide⟩,⟨6, by decide⟩,⟨52, by decide⟩,⟨53, by decide⟩,⟨54, by decide⟩,⟨55, by decide⟩,⟨56, by decide⟩,⟨57, by decide⟩,⟨58, by decide⟩,⟨59, by decide⟩,⟨7, by decide⟩,⟨60, by decide⟩,⟨61, by decide⟩,⟨62, by decide⟩,⟨63, by decide⟩,⟨64, by decide⟩,⟨65, by decide⟩,⟨66, by decide⟩,⟨8, by decide⟩,⟨67, by decide⟩,⟨68, by decide⟩,⟨69, by decide⟩,⟨70, by decide⟩,⟨71, by decide⟩,⟨9, by decide⟩,⟨72, by decide⟩,⟨73, by decide⟩,⟨74, by decide⟩,⟨75, by decide⟩,⟨76, by decide⟩,⟨77, by decide⟩,⟨78, by decide⟩,⟨79, by decide⟩,⟨80, by decide⟩,⟨81, by decide⟩,⟨82, by decide⟩,⟨83, by decide⟩,⟨84, by decide⟩,⟨10, by decide⟩,⟨85, by decide⟩,⟨86, by decide⟩,⟨87, by decide⟩,⟨88, by decide⟩,⟨89, by decide⟩,⟨90, by decide⟩,⟨91, by decide⟩,⟨92, by decide⟩,⟨11, by decide⟩,⟨93, by decide⟩,⟨94, by decide⟩,⟨95, by decide⟩,⟨96, by decide⟩,⟨97, by decide⟩,⟨98, by decide⟩,⟨99, by decide⟩,⟨12, by decide⟩,⟨100, by decide⟩,⟨101, by decide⟩,⟨102, by decide⟩,⟨103, by decide⟩,⟨104, by decide⟩,⟨105, by decide⟩,⟨106, by decide⟩,⟨107, by decide⟩,⟨108, by decide⟩,⟨109, by decide⟩,⟨13, by decide⟩,⟨110, by decide⟩,⟨111, by decide⟩,⟨112, by decide⟩,⟨113, by decide⟩,⟨114, by decide⟩]
theorem family_coverage : (NumericalData.groups.flatMap Group.families).Perm NumericalData.families.zipIdx := by
  let pair (i : Fin NumericalData.families.length) := (NumericalData.families[i], i.val)
  have left : NumericalData.groups.flatMap Group.families = orderedIDs.map pair := rfl
  have right : (List.finRange NumericalData.families.length).map pair = NumericalData.families.zipIdx := rfl
  have permutation : orderedIDs.Perm (List.finRange NumericalData.families.length) := by decide +kernel
  rw [left, ← right]
  exact permutation.map pair
#print axioms family_coverage

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates

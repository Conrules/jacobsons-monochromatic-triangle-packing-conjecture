import Jacobson.CertificateGramPSDReuse
import Jacobson.CertificateRootedPackedLookup

namespace Jacobson.Certificate.Flags

open PackedGram

def FamilyLookup.withEntry (shape : Family) (entry : Nat → Nat → Int) : FamilyLookup where
  family := {shape with values := (entryCoefficients shape.dimension entry).toArray}
  entry := fun i j => entry i.val j.val
  correct i j := by
    change (entryCoefficients shape.dimension entry).toArray[
      shape.dimension * j.val + i.val]?.getD 0 = entry i.val j.val
    rw [List.getElem?_toArray, entryCoefficients_get]

end Jacobson.Certificate.Flags

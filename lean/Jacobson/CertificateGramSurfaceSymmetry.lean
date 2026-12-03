import Jacobson.CertificateGramEntrySymmetry

namespace Jacobson.Certificate.PackedGram

theorem CheckedTiles.symmetricEntry {base d : Nat} {raw : List WideRankVector} {table : SliceTable}
    (h : CheckedTiles base d raw 0 d table) (coefficients : List Int) (entry : Nat → Nat → Int)
    (representation : coefficients = table.coefficients base d)
    (lookup : ∀ i j : Fin d, coefficients[d*j.val+i.val]?.getD 0 = entry i.val j.val)
    (i j : Fin d) : entry i.val j.val = entry j.val i.val := by
  rw [← lookup i j, ← lookup j i, representation]
  exact h.symmetric i j

end Jacobson.Certificate.PackedGram

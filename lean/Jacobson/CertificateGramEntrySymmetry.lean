import Jacobson.CertificateGramPackedEntryAssembly
import Jacobson.CertificateFlagMatrixAccess
import Jacobson.CertificateDigitGram

namespace Jacobson.Certificate.PackedGram

theorem rankEntry_symmetric (rows : List RankVector) (i j : Nat) :
    rankEntry rows i j = rankEntry rows j i := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  rw [mul_comm (r.vector[j]?.getD 0) (r.vector[i]?.getD 0)]

theorem rankArrayEntry_symmetric (rows : List RankArray) (i j : Nat) :
    rankArrayEntry rows i j = rankArrayEntry rows j i := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  unfold RankArray.entry
  rw [mul_comm (r.values[j]?.getD 0) (r.values[i]?.getD 0)]

theorem CheckedTiles.symmetric {base d : Nat} {raw : List WideRankVector} {table : SliceTable}
    (h : CheckedTiles base d raw 0 d table) (i j : Fin d) :
    (table.coefficients base d)[d*j.val+i.val]?.getD 0 =
      (table.coefficients base d)[d*i.val+j.val]?.getD 0 := by
  let rows := raw.map (WideRankVector.decode base d)
  have shape : ∀ r ∈ rows, r.vector.length = d := by
    intro r hr
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
    exact s.length_decode base d
  have cell (a b : Fin d) : (table.coefficients base d)[d*b.val+a.val]?.getD 0 =
      rankEntry rows a.val b.val := by
    have res := rankEntry_eq d rows shape a b
    dsimp only [rows] at res
    rw [List.getElem?_toArray, h.coefficients (by simp)] at res
    exact res
  rw [cell, cell, rankEntry_symmetric rows i.val j.val]

end Jacobson.Certificate.PackedGram

namespace Jacobson.Certificate.DigitGram

theorem entry_symmetric (width : Nat) (rows : List Nat) (i j : Nat) :
    entry width rows i j = entry width rows j i := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  exact mul_comm _ _

#print axioms entry_symmetric
#print axioms PackedGram.CheckedTiles.symmetric

end Jacobson.Certificate.DigitGram

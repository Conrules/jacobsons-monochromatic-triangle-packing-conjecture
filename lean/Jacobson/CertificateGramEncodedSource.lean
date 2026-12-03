import Jacobson.CertificateGramSlices
import Jacobson.CertificateSizedRank

namespace Jacobson.Certificate.PackedGram

private def rankData (row : RankVector) : Nat × List Int :=
  (row.multiplier, row.vector)

private theorem rankData_inj : Function.Injective rankData := by
  rintro ⟨w,v⟩ ⟨x,y⟩ same
  have pair : (w,v) = (x,y) := same
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  rfl

def sameRankRows (left right : List RankVector) : Bool :=
  left.map rankData == right.map rankData

theorem sameRankRows_sound {left right : List RankVector}
    (checked : sameRankRows left right = true) : left = right :=
  (List.map_injective_iff.mpr rankData_inj) (beq_iff_eq.mp checked)

theorem sameRankRows_of_chunks (left right : List RankVector) (cut : Nat)
    (first : sameRankRows (left.take cut) (right.take cut) = true)
    (last : sameRankRows (left.drop cut) (right.drop cut) = true) : left = right := by
  calc
    left = left.take cut ++ left.drop cut := (List.take_append_drop cut left).symm
    _ = right.take cut ++ right.drop cut := by rw [sameRankRows_sound first, sameRankRows_sound last]
    _ = right := List.take_append_drop cut right

end Jacobson.Certificate.PackedGram

import Group08
import Jacobson.CertificateGramEncodedSource
import Jacobson.CertificateGramLarge.Group08

namespace Jacobson.Certificate.PackedGram.Matrix8
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sameRowsFrom247 : decoded.drop 247 =
    UniversalLower.GramMatrices.rows8.drop 247 := by
  apply sameRankRows_sound
  decide +kernel

private theorem sameRowsFrom240 : decoded.drop 240 = UniversalLower.GramMatrices.rows8.drop 240 := by
  apply sameRankRows_of_chunks _ _ 7
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 247) (UniversalLower.GramMatrices.rows8.drop 247) = true
    rw [sameRowsFrom247]
    simp [sameRankRows]

private theorem sameRowsFrom224 : decoded.drop 224 = UniversalLower.GramMatrices.rows8.drop 224 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 240) (UniversalLower.GramMatrices.rows8.drop 240) = true
    rw [sameRowsFrom240]
    simp [sameRankRows]

private theorem sameRowsFrom208 : decoded.drop 208 = UniversalLower.GramMatrices.rows8.drop 208 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 224) (UniversalLower.GramMatrices.rows8.drop 224) = true
    rw [sameRowsFrom224]
    simp [sameRankRows]

private theorem sameRowsFrom192 : decoded.drop 192 = UniversalLower.GramMatrices.rows8.drop 192 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 208) (UniversalLower.GramMatrices.rows8.drop 208) = true
    rw [sameRowsFrom208]
    simp [sameRankRows]

private theorem sameRowsFrom176 : decoded.drop 176 = UniversalLower.GramMatrices.rows8.drop 176 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 192) (UniversalLower.GramMatrices.rows8.drop 192) = true
    rw [sameRowsFrom192]
    simp [sameRankRows]

private theorem sameRowsFrom160 : decoded.drop 160 = UniversalLower.GramMatrices.rows8.drop 160 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 176) (UniversalLower.GramMatrices.rows8.drop 176) = true
    rw [sameRowsFrom176]
    simp [sameRankRows]

private theorem sameRowsFrom144 : decoded.drop 144 = UniversalLower.GramMatrices.rows8.drop 144 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 160) (UniversalLower.GramMatrices.rows8.drop 160) = true
    rw [sameRowsFrom160]
    simp [sameRankRows]

private theorem sameRowsFrom128 : decoded.drop 128 = UniversalLower.GramMatrices.rows8.drop 128 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 144) (UniversalLower.GramMatrices.rows8.drop 144) = true
    rw [sameRowsFrom144]
    simp [sameRankRows]

private theorem sameRowsFrom112 : decoded.drop 112 = UniversalLower.GramMatrices.rows8.drop 112 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 128) (UniversalLower.GramMatrices.rows8.drop 128) = true
    rw [sameRowsFrom128]
    simp [sameRankRows]

private theorem sameRowsFrom96 : decoded.drop 96 = UniversalLower.GramMatrices.rows8.drop 96 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 112) (UniversalLower.GramMatrices.rows8.drop 112) = true
    rw [sameRowsFrom112]
    simp [sameRankRows]

private theorem sameRowsFrom80 : decoded.drop 80 = UniversalLower.GramMatrices.rows8.drop 80 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 96) (UniversalLower.GramMatrices.rows8.drop 96) = true
    rw [sameRowsFrom96]
    simp [sameRankRows]

private theorem sameRowsFrom64 : decoded.drop 64 = UniversalLower.GramMatrices.rows8.drop 64 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 80) (UniversalLower.GramMatrices.rows8.drop 80) = true
    rw [sameRowsFrom80]
    simp [sameRankRows]

private theorem sameRowsFrom48 : decoded.drop 48 = UniversalLower.GramMatrices.rows8.drop 48 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 64) (UniversalLower.GramMatrices.rows8.drop 64) = true
    rw [sameRowsFrom64]
    simp [sameRankRows]

private theorem sameRowsFrom32 : decoded.drop 32 = UniversalLower.GramMatrices.rows8.drop 32 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 48) (UniversalLower.GramMatrices.rows8.drop 48) = true
    rw [sameRowsFrom48]
    simp [sameRankRows]

private theorem sameRowsFrom16 : decoded.drop 16 = UniversalLower.GramMatrices.rows8.drop 16 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 32) (UniversalLower.GramMatrices.rows8.drop 32) = true
    rw [sameRowsFrom32]
    simp [sameRankRows]

private theorem sameRowsFrom0 : decoded.drop 0 = UniversalLower.GramMatrices.rows8.drop 0 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 16) (UniversalLower.GramMatrices.rows8.drop 16) = true
    rw [sameRowsFrom16]
    simp [sameRankRows]

theorem originalRows : decoded = UniversalLower.GramMatrices.rows8 := by simpa using sameRowsFrom0

theorem originalMatrix : UniversalLower.GramMatrices.matrix8Full = from0 := by
  unfold UniversalLower.GramMatrices.matrix8Full
  rw [← originalRows]
  exact exactFrom0

end Jacobson.Certificate.PackedGram.Matrix8

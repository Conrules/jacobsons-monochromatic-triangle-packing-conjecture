import Group09
import Jacobson.CertificateGramEncodedSource
import Jacobson.CertificateGramLarge.Group09

namespace Jacobson.Certificate.PackedGram.Matrix9
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private theorem sameRowsFrom550 : decoded.drop 550 =
    UniversalLower.GramMatrices.rows9.drop 550 := by
  apply sameRankRows_sound
  decide +kernel

private theorem sameRowsFrom544 : decoded.drop 544 = UniversalLower.GramMatrices.rows9.drop 544 := by
  apply sameRankRows_of_chunks _ _ 6
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 550) (UniversalLower.GramMatrices.rows9.drop 550) = true
    rw [sameRowsFrom550]
    simp [sameRankRows]

private theorem sameRowsFrom528 : decoded.drop 528 = UniversalLower.GramMatrices.rows9.drop 528 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 544) (UniversalLower.GramMatrices.rows9.drop 544) = true
    rw [sameRowsFrom544]
    simp [sameRankRows]

private theorem sameRowsFrom512 : decoded.drop 512 = UniversalLower.GramMatrices.rows9.drop 512 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 528) (UniversalLower.GramMatrices.rows9.drop 528) = true
    rw [sameRowsFrom528]
    simp [sameRankRows]

private theorem sameRowsFrom496 : decoded.drop 496 = UniversalLower.GramMatrices.rows9.drop 496 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 512) (UniversalLower.GramMatrices.rows9.drop 512) = true
    rw [sameRowsFrom512]
    simp [sameRankRows]

private theorem sameRowsFrom480 : decoded.drop 480 = UniversalLower.GramMatrices.rows9.drop 480 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 496) (UniversalLower.GramMatrices.rows9.drop 496) = true
    rw [sameRowsFrom496]
    simp [sameRankRows]

private theorem sameRowsFrom464 : decoded.drop 464 = UniversalLower.GramMatrices.rows9.drop 464 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 480) (UniversalLower.GramMatrices.rows9.drop 480) = true
    rw [sameRowsFrom480]
    simp [sameRankRows]

private theorem sameRowsFrom448 : decoded.drop 448 = UniversalLower.GramMatrices.rows9.drop 448 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 464) (UniversalLower.GramMatrices.rows9.drop 464) = true
    rw [sameRowsFrom464]
    simp [sameRankRows]

private theorem sameRowsFrom432 : decoded.drop 432 = UniversalLower.GramMatrices.rows9.drop 432 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 448) (UniversalLower.GramMatrices.rows9.drop 448) = true
    rw [sameRowsFrom448]
    simp [sameRankRows]

private theorem sameRowsFrom416 : decoded.drop 416 = UniversalLower.GramMatrices.rows9.drop 416 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 432) (UniversalLower.GramMatrices.rows9.drop 432) = true
    rw [sameRowsFrom432]
    simp [sameRankRows]

private theorem sameRowsFrom400 : decoded.drop 400 = UniversalLower.GramMatrices.rows9.drop 400 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 416) (UniversalLower.GramMatrices.rows9.drop 416) = true
    rw [sameRowsFrom416]
    simp [sameRankRows]

private theorem sameRowsFrom384 : decoded.drop 384 = UniversalLower.GramMatrices.rows9.drop 384 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 400) (UniversalLower.GramMatrices.rows9.drop 400) = true
    rw [sameRowsFrom400]
    simp [sameRankRows]

private theorem sameRowsFrom368 : decoded.drop 368 = UniversalLower.GramMatrices.rows9.drop 368 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 384) (UniversalLower.GramMatrices.rows9.drop 384) = true
    rw [sameRowsFrom384]
    simp [sameRankRows]

private theorem sameRowsFrom352 : decoded.drop 352 = UniversalLower.GramMatrices.rows9.drop 352 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 368) (UniversalLower.GramMatrices.rows9.drop 368) = true
    rw [sameRowsFrom368]
    simp [sameRankRows]

private theorem sameRowsFrom336 : decoded.drop 336 = UniversalLower.GramMatrices.rows9.drop 336 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 352) (UniversalLower.GramMatrices.rows9.drop 352) = true
    rw [sameRowsFrom352]
    simp [sameRankRows]

private theorem sameRowsFrom320 : decoded.drop 320 = UniversalLower.GramMatrices.rows9.drop 320 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 336) (UniversalLower.GramMatrices.rows9.drop 336) = true
    rw [sameRowsFrom336]
    simp [sameRankRows]

private theorem sameRowsFrom304 : decoded.drop 304 = UniversalLower.GramMatrices.rows9.drop 304 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 320) (UniversalLower.GramMatrices.rows9.drop 320) = true
    rw [sameRowsFrom320]
    simp [sameRankRows]

private theorem sameRowsFrom288 : decoded.drop 288 = UniversalLower.GramMatrices.rows9.drop 288 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 304) (UniversalLower.GramMatrices.rows9.drop 304) = true
    rw [sameRowsFrom304]
    simp [sameRankRows]

private theorem sameRowsFrom272 : decoded.drop 272 = UniversalLower.GramMatrices.rows9.drop 272 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 288) (UniversalLower.GramMatrices.rows9.drop 288) = true
    rw [sameRowsFrom288]
    simp [sameRankRows]

private theorem sameRowsFrom256 : decoded.drop 256 = UniversalLower.GramMatrices.rows9.drop 256 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 272) (UniversalLower.GramMatrices.rows9.drop 272) = true
    rw [sameRowsFrom272]
    simp [sameRankRows]

private theorem sameRowsFrom240 : decoded.drop 240 = UniversalLower.GramMatrices.rows9.drop 240 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 256) (UniversalLower.GramMatrices.rows9.drop 256) = true
    rw [sameRowsFrom256]
    simp [sameRankRows]

private theorem sameRowsFrom224 : decoded.drop 224 = UniversalLower.GramMatrices.rows9.drop 224 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 240) (UniversalLower.GramMatrices.rows9.drop 240) = true
    rw [sameRowsFrom240]
    simp [sameRankRows]

private theorem sameRowsFrom208 : decoded.drop 208 = UniversalLower.GramMatrices.rows9.drop 208 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 224) (UniversalLower.GramMatrices.rows9.drop 224) = true
    rw [sameRowsFrom224]
    simp [sameRankRows]

private theorem sameRowsFrom192 : decoded.drop 192 = UniversalLower.GramMatrices.rows9.drop 192 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 208) (UniversalLower.GramMatrices.rows9.drop 208) = true
    rw [sameRowsFrom208]
    simp [sameRankRows]

private theorem sameRowsFrom176 : decoded.drop 176 = UniversalLower.GramMatrices.rows9.drop 176 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 192) (UniversalLower.GramMatrices.rows9.drop 192) = true
    rw [sameRowsFrom192]
    simp [sameRankRows]

private theorem sameRowsFrom160 : decoded.drop 160 = UniversalLower.GramMatrices.rows9.drop 160 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 176) (UniversalLower.GramMatrices.rows9.drop 176) = true
    rw [sameRowsFrom176]
    simp [sameRankRows]

private theorem sameRowsFrom144 : decoded.drop 144 = UniversalLower.GramMatrices.rows9.drop 144 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 160) (UniversalLower.GramMatrices.rows9.drop 160) = true
    rw [sameRowsFrom160]
    simp [sameRankRows]

private theorem sameRowsFrom128 : decoded.drop 128 = UniversalLower.GramMatrices.rows9.drop 128 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 144) (UniversalLower.GramMatrices.rows9.drop 144) = true
    rw [sameRowsFrom144]
    simp [sameRankRows]

private theorem sameRowsFrom112 : decoded.drop 112 = UniversalLower.GramMatrices.rows9.drop 112 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 128) (UniversalLower.GramMatrices.rows9.drop 128) = true
    rw [sameRowsFrom128]
    simp [sameRankRows]

private theorem sameRowsFrom96 : decoded.drop 96 = UniversalLower.GramMatrices.rows9.drop 96 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 112) (UniversalLower.GramMatrices.rows9.drop 112) = true
    rw [sameRowsFrom112]
    simp [sameRankRows]

private theorem sameRowsFrom80 : decoded.drop 80 = UniversalLower.GramMatrices.rows9.drop 80 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 96) (UniversalLower.GramMatrices.rows9.drop 96) = true
    rw [sameRowsFrom96]
    simp [sameRankRows]

private theorem sameRowsFrom64 : decoded.drop 64 = UniversalLower.GramMatrices.rows9.drop 64 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 80) (UniversalLower.GramMatrices.rows9.drop 80) = true
    rw [sameRowsFrom80]
    simp [sameRankRows]

private theorem sameRowsFrom48 : decoded.drop 48 = UniversalLower.GramMatrices.rows9.drop 48 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 64) (UniversalLower.GramMatrices.rows9.drop 64) = true
    rw [sameRowsFrom64]
    simp [sameRankRows]

private theorem sameRowsFrom32 : decoded.drop 32 = UniversalLower.GramMatrices.rows9.drop 32 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 48) (UniversalLower.GramMatrices.rows9.drop 48) = true
    rw [sameRowsFrom48]
    simp [sameRankRows]

private theorem sameRowsFrom16 : decoded.drop 16 = UniversalLower.GramMatrices.rows9.drop 16 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 32) (UniversalLower.GramMatrices.rows9.drop 32) = true
    rw [sameRowsFrom32]
    simp [sameRankRows]

private theorem sameRowsFrom0 : decoded.drop 0 = UniversalLower.GramMatrices.rows9.drop 0 := by
  apply sameRankRows_of_chunks _ _ 16
  · decide +kernel
  · rw [List.drop_drop, List.drop_drop]
    change sameRankRows (decoded.drop 16) (UniversalLower.GramMatrices.rows9.drop 16) = true
    rw [sameRowsFrom16]
    simp [sameRankRows]

theorem originalRows : decoded = UniversalLower.GramMatrices.rows9 := by simpa using sameRowsFrom0

theorem originalMatrix : UniversalLower.GramMatrices.matrix9Full = from0 := by
  unfold UniversalLower.GramMatrices.matrix9Full
  rw [← originalRows]
  exact exactFrom0

end Jacobson.Certificate.PackedGram.Matrix9

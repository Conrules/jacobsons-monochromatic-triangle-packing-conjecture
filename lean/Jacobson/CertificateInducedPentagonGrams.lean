import Jacobson.CertificateInducedPentagonData

namespace Jacobson.Certificate.InducedPentagon

open Flags

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem block00_checked : block00.checkGram = true := by decide +kernel

theorem block01_checked : block01.checkGram = true := by decide +kernel

theorem block02_checked : block02.checkGram = true := by decide +kernel

theorem block03_checked : block03.checkGram = true := by decide +kernel

theorem block04_checked : block04.checkGram = true := by decide +kernel

theorem block05_checked : block05.checkGram = true := by decide +kernel

theorem block06_checked : block06.checkGram = true := by decide +kernel

theorem block07_checked : block07.checkGram = true := by decide +kernel

theorem block08_checked : block08.checkGram = true := by decide +kernel

theorem block09_checked : block09.checkGram = true := by decide +kernel

theorem block10_checked : block10.checkGram = true := by decide +kernel

theorem block11_checked : block11.checkGram = true := by decide +kernel

theorem block12_checked : block12.checkGram = true := by decide +kernel

theorem block13_checked : block13.checkGram = true := by decide +kernel

theorem grams_checked : ∀ b ∈ certificate.blocks, b.checkGram = true := by
  intro b hb
  simp only [certificate,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block00_checked
  · exact block01_checked
  · exact block02_checked
  · exact block03_checked
  · exact block04_checked
  · exact block05_checked
  · exact block06_checked
  · exact block07_checked
  · exact block08_checked
  · exact block09_checked
  · exact block10_checked
  · exact block11_checked
  · exact block12_checked
  · exact block13_checked

end Jacobson.Certificate.InducedPentagon

import Jacobson.PentagonFinite
import Jacobson.PentagonProduct
import Mathlib.Tactic

namespace Jacobson.Pentagon

open scoped BigOperators

noncomputable section

def bitWord (b0 b1 b2 b3 b4 : Bool) : Vertex → Bool := ![b0,b1,b2,b3,b4]

def wordProbability (p0 p1 p2 p3 p4 : ℝ) (word : Vertex → Bool) : ℝ :=
  (if word 0 then p0 else 1-p0) *
  (if word 1 then p1 else 1-p1) *
  (if word 2 then p2 else 1-p2) *
  (if word 3 then p3 else 1-p3) *
  (if word 4 then p4 else 1-p4)

def allBitWords : List (Vertex → Bool) := [
  bitWord false false false false false,
  bitWord true false false false false,
  bitWord false true false false false,
  bitWord true true false false false,
  bitWord false false true false false,
  bitWord true false true false false,
  bitWord false true true false false,
  bitWord true true true false false,
  bitWord false false false true false,
  bitWord true false false true false,
  bitWord false true false true false,
  bitWord true true false true false,
  bitWord false false true true false,
  bitWord true false true true false,
  bitWord false true true true false,
  bitWord true true true true false,
  bitWord false false false false true,
  bitWord true false false false true,
  bitWord false true false false true,
  bitWord true true false false true,
  bitWord false false true false true,
  bitWord true false true false true,
  bitWord false true true false true,
  bitWord true true true false true,
  bitWord false false false true true,
  bitWord true false false true true,
  bitWord false true false true true,
  bitWord true true false true true,
  bitWord false false true true true,
  bitWord true false true true true,
  bitWord false true true true true,
  bitWord true true true true true]
def cloneBitWords : List (Vertex → Bool) := [
  bitWord false true false false true,
  bitWord true true false false true,
  bitWord true false true false false,
  bitWord true true true false false,
  bitWord false true false true false,
  bitWord false true true true false,
  bitWord false false true false true,
  bitWord false false true true true,
  bitWord true false false true false,
  bitWord true false false true true]
theorem allBitWords_nodup : allBitWords.Nodup := by decide
theorem cloneBitWords_nodup : cloneBitWords.Nodup := by decide
theorem allBitWords_univ :
    allBitWords.toFinset = (Finset.univ : Finset (Vertex → Bool)) := by decide
theorem cloneBitWords_filter :
    cloneBitWords.toFinset = Finset.univ.filter (fun word : Vertex → Bool => ∃ i, Clone word i) := by decide

theorem word_probability_total (p0 p1 p2 p3 p4 : ℝ) :
    (∑ word : Vertex → Bool, wordProbability p0 p1 p2 p3 p4 word) = 1 := by
  rw [← allBitWords_univ, List.sum_toFinset _ allBitWords_nodup]
  simp [allBitWords, wordProbability, bitWord]
  <;> ring

theorem clone_probability_polynomial (p0 p1 p2 p3 p4 : ℝ) :
    (∑ word ∈ Finset.univ.filter (fun word : Vertex → Bool => ∃ i, Clone word i),
      wordProbability p0 p1 p2 p3 p4 word) = 1-cloneBadProbability p0 p1 p2 p3 p4 := by
  rw [← cloneBitWords_filter, List.sum_toFinset _ cloneBitWords_nodup]
  simp [cloneBitWords, wordProbability, bitWord, cloneBadProbability]
  <;> ring

theorem bad_probability_polynomial (p0 p1 p2 p3 p4 : ℝ) :
    (∑ word ∈ Finset.univ.filter (fun word : Vertex → Bool => ∀ i, ¬ Clone word i),
      wordProbability p0 p1 p2 p3 p4 word) = cloneBadProbability p0 p1 p2 p3 p4 := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Vertex → Bool)) (fun word => ∃ i, Clone word i)
    (wordProbability p0 p1 p2 p3 p4)
  simp only [not_exists] at hsplit
  rw [word_probability_total, clone_probability_polynomial] at hsplit
  linarith

theorem product_measure_nonclone_bound (p0 p1 p2 p3 p4 : ℝ)
    (hp0 : 0 ≤ p0 ∧ p0 ≤ 1) (hp1 : 0 ≤ p1 ∧ p1 ≤ 1)
    (hp2 : 0 ≤ p2 ∧ p2 ≤ 1) (hp3 : 0 ≤ p3 ∧ p3 ≤ 1)
    (hp4 : 0 ≤ p4 ∧ p4 ≤ 1) :
    (3/10)*minCloneDistance p0 p1 p2 p3 p4 ≤
      ∑ word ∈ Finset.univ.filter (fun word : Vertex → Bool => ∀ i, ¬ Clone word i),
        wordProbability p0 p1 p2 p3 p4 word := by
  rw [bad_probability_polynomial]
  exact independent_bits_nonclone_bound p0 p1 p2 p3 p4 hp0 hp1 hp2 hp3 hp4

end
end Jacobson.Pentagon

import Jacobson.PentagonProductSemantics
import Mathlib.Tactic

/-! The five affine expressions in the product lemma are the actual
expected Hamming distances from the four fixed coordinates of a clone. -/
namespace Jacobson.Pentagon

open scoped BigOperators

noncomputable section

set_option maxHeartbeats 3000000

def expectedCloneDistance (p0 p1 p2 p3 p4 : ℝ) (r : Vertex) : ℝ :=
  ∑ word : Vertex → Bool, wordProbability p0 p1 p2 p3 p4 word *
    ∑ j : Vertex, if j = r then (0 : ℝ) else if word j = red r j then 0 else 1

def distanceVector (p0 p1 p2 p3 p4 : ℝ) : Vertex → ℝ :=
  ![cloneDistance0 p0 p1 p2 p3 p4, cloneDistance1 p0 p1 p2 p3 p4,
    cloneDistance2 p0 p1 p2 p3 p4, cloneDistance3 p0 p1 p2 p3 p4,
    cloneDistance4 p0 p1 p2 p3 p4]

private theorem sum_fin5 (f : Vertex → ℝ) :
    (∑ i, f i) = f 0+f 1+f 2+f 3+f 4 := by
  have hl : ([0,1,2,3,4] : List Vertex).Nodup := by decide
  have hu : ([0,1,2,3,4] : List Vertex).toFinset = Finset.univ := by decide
  rw [← hu, List.sum_toFinset f hl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

theorem expected_clone_distance_formula (p0 p1 p2 p3 p4 : ℝ) (r : Vertex) :
    expectedCloneDistance p0 p1 p2 p3 p4 r = distanceVector p0 p1 p2 p3 p4 r := by
  unfold expectedCloneDistance
  simp_rw [sum_fin5]
  rw [← allBitWords_univ, List.sum_toFinset _ allBitWords_nodup]
  fin_cases r <;>
    simp [allBitWords, wordProbability, bitWord, red,
      distanceVector, cloneDistance0, cloneDistance1, cloneDistance2,
      cloneDistance3, cloneDistance4] <;> ring

theorem product_measure_distance_bound (p0 p1 p2 p3 p4 : ℝ)
    (hp0 : 0 ≤ p0 ∧ p0 ≤ 1) (hp1 : 0 ≤ p1 ∧ p1 ≤ 1)
    (hp2 : 0 ≤ p2 ∧ p2 ≤ 1) (hp3 : 0 ≤ p3 ∧ p3 ≤ 1)
    (hp4 : 0 ≤ p4 ∧ p4 ≤ 1)
    (d : ℝ) (hd : ∀ r, d ≤ expectedCloneDistance p0 p1 p2 p3 p4 r) :
    (3/10)*d ≤
      ∑ word ∈ Finset.univ.filter (fun word : Vertex → Bool => ∀ i, ¬ Clone word i),
        wordProbability p0 p1 p2 p3 p4 word := by
  have h := product_measure_nonclone_bound p0 p1 p2 p3 p4 hp0 hp1 hp2 hp3 hp4
  have hmin : d ≤ minCloneDistance p0 p1 p2 p3 p4 := by
    unfold minCloneDistance
    apply le_min
    · simpa [expected_clone_distance_formula, distanceVector] using hd 0
    apply le_min
    · simpa [expected_clone_distance_formula, distanceVector] using hd 1
    apply le_min
    · simpa [expected_clone_distance_formula, distanceVector] using hd 2
    apply le_min
    · simpa [expected_clone_distance_formula, distanceVector] using hd 3
    · simpa [expected_clone_distance_formula, distanceVector] using hd 4
  linarith

end
end Jacobson.Pentagon

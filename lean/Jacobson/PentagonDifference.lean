import Mathlib.Tactic

/-! The five-node difference-constraint construction used to select the
biased allocation proportions. -/
namespace Jacobson.Pentagon

open scoped BigOperators

def pathValue (L C : Fin 5 → ℝ) (i : Fin 5) : ℕ → ℝ
  | 0 => L i
  | n+1 => pathValue L C (i-1) n-C (i-1)

theorem pathValue_step (L C : Fin 5 → ℝ) (i : Fin 5) (n : ℕ) :
    pathValue L C (i+1) (n+1) = pathValue L C i n-C i := by
  simp [pathValue]

theorem pathValue_full_cycle (L C : Fin 5 → ℝ) (i : Fin 5) :
    pathValue L C i 5 = L i-(∑ j, C j) := by
  fin_cases i
  · change L 0-C 0-C 1-C 2-C 3-C 4 =
      L 0-(C 0+(C 1+(C 2+(C 3+(C 4+0)))))
    ring
  · change L 1-C 1-C 2-C 3-C 4-C 0 =
      L 1-(C 0+(C 1+(C 2+(C 3+(C 4+0)))))
    ring
  · change L 2-C 2-C 3-C 4-C 0-C 1 =
      L 2-(C 0+(C 1+(C 2+(C 3+(C 4+0)))))
    ring
  · change L 3-C 3-C 4-C 0-C 1-C 2 =
      L 3-(C 0+(C 1+(C 2+(C 3+(C 4+0)))))
    ring
  · change L 4-C 4-C 0-C 1-C 2-C 3 =
      L 4-(C 0+(C 1+(C 2+(C 3+(C 4+0)))))
    ring

/-- Positive cycle sum and all length-zero through length-four path
comparisons construct a feasible point explicitly as a finite maximum. -/
theorem five_cycle_difference_feasible
    (L U C : Fin 5 → ℝ)
    (hcycle : 0 ≤ ∑ i, C i)
    (hpaths : ∀ i : Fin 5, ∀ n : Fin 5, pathValue L C i n.val ≤ U i) :
    ∃ v : Fin 5 → ℝ, ∀ i, L i ≤ v i ∧ v i ≤ U i ∧ v i-C i ≤ v (i+1) := by
  let v : Fin 5 → ℝ :=
    fun i => Finset.univ.sup' Finset.univ_nonempty (fun n : Fin 5 => pathValue L C i n.val)
  have hmax : ∀ i (n : Fin 5), pathValue L C i n.val ≤ v i :=
    fun i n => Finset.le_sup' (fun n : Fin 5 => pathValue L C i n.val) (Finset.mem_univ n)
  have hlo : ∀ i, L i ≤ v i := by
    intro i
    exact hmax i 0
  refine ⟨v, ?_⟩
  intro i
  refine ⟨hlo i, ?_, ?_⟩
  · exact (Finset.sup'_le_iff _ _).2 (fun n _ => hpaths i n)
  · suffices hv : v i ≤ v (i+1)+C i by linarith
    apply (Finset.sup'_le_iff _ _).2
    intro n _
    by_cases hn : n.val < 4
    · let next : Fin 5 := ⟨n.val+1, by omega⟩
      have hp := hmax (i+1) next
      change pathValue L C (i+1) (n.val+1) ≤ v (i+1) at hp
      rw [pathValue_step] at hp
      linarith
    · have hn4 : n.val = 4 := by omega
      have hfull := pathValue_full_cycle L C (i+1)
      have hstep : pathValue L C (i+1) 5 = pathValue L C i 4-C i :=
        pathValue_step L C i 4
      rw [hn4]
      linarith [hlo (i+1)]

end Jacobson.Pentagon

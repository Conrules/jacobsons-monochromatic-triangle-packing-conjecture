import Lean

/-! Read a fixed-width block list without flattening every block first. -/
namespace Jacobson.Certificate.RootNumerics.PosePartitionLookup

def hit {α : Type} (blocks : List (List α)) (i : Nat) : Option α :=
  blocks[i/60]?.bind fun block => block[i%60]?

theorem hit_eq_flatten {α : Type} (blocks : List (List α))
    (hWidths : ∀ b ∈ blocks, b.length = 60) (i : Nat) :
    hit blocks i = blocks.flatten[i]? := by
  induction blocks generalizing i with
  | nil => simp [hit]
  | cons head tail ih =>
    have head_width : head.length = 60 := hWidths head List.mem_cons_self
    have rest_width : ∀ b ∈ tail, b.length = 60 :=
      fun b hb => hWidths b (List.mem_cons_of_mem head hb)
    by_cases hf : i < 60
    · have h0 : i/60 = 0 := Nat.div_eq_of_lt hf
      have hrem : i%60 = i := Nat.mod_eq_of_lt hf
      have below : i < head.length := by simpa only [head_width] using hf
      simp only [hit, h0, hrem, List.getElem?_cons_zero, Option.bind,
        List.flatten_cons, List.getElem?_append_left below]
    · have hdiv : i/60 = (i-60)/60+1 := by omega
      have hrem : i%60 = (i-60)%60 := by omega
      have above : head.length ≤ i := by simpa only [head_width] using (Nat.le_of_not_gt hf)
      simp only [hit, hdiv, hrem, List.getElem?_cons_succ, List.flatten_cons,
        List.getElem?_append_right above, head_width]
      exact ih rest_width (i-60)

end Jacobson.Certificate.RootNumerics.PosePartitionLookup

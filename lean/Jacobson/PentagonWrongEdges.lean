import Jacobson.PentagonBadModel
import Mathlib.Tactic

namespace Jacobson.Pentagon
open Finset
noncomputable section

theorem templateColor_symmetric (i j : Fin 5) :
    BadModel.templateColor i j = BadModel.templateColor j i := by
  unfold BadModel.templateColor
  rw [red_symmetric i j]

def wrongCrossEdges {V : Type*} [Fintype V] [DecidableEq V]
    (χ : Coloring V) (label : V → Fin 5) : Finset (Edge V) :=
  univ.filter (fun e => ∃ x ∈ e.val, ∃ y ∈ e.val,
    label x ≠ label y ∧ χ e ≠ BadModel.templateColor (label x) (label y))

theorem wrongCross_pair_iff {V : Type*} [Fintype V] [DecidableEq V]
    (χ : Coloring V) (label : V → Fin 5) (x y : V) (hxy : x ≠ y) :
    pairEdge x y hxy ∈ wrongCrossEdges χ label ↔
      label x ≠ label y ∧ χ (pairEdge x y hxy) ≠ BadModel.templateColor (label x) (label y) := by
  simp only [wrongCrossEdges,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨a,ha,b,hb,hlab,hcol⟩
    have ha' : a = x ∨ a = y := by simpa [pairEdge] using ha
    have hb' : b = x ∨ b = y := by simpa [pairEdge] using hb
    rcases ha' with hax | hay
    · subst a
      rcases hb' with hbx | hby
      · subst b
        exact (hlab rfl).elim
      · subst b
        exact ⟨hlab,hcol⟩
    · subst a
      rcases hb' with hbx | hby
      · subst b
        exact ⟨Ne.symm hlab,by simpa only [templateColor_symmetric (label y) (label x)] using hcol⟩
      · subst b
        exact (hlab rfl).elim
  · rintro ⟨hlab,hcol⟩
    exact ⟨x,by simp [pairEdge],y,by simp [pairEdge],hlab,hcol⟩

end
end Jacobson.Pentagon

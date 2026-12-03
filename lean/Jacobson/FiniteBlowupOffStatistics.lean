
import Jacobson.FiniteBlowup

/-! Normalized ordered pair statistics with the diagonal removed. -/
namespace Jacobson.Blowup

open Finset FiniteEmbedding Filter
open scoped Topology

variable {V : Type} [Fintype V] [DecidableEq V] (M : FiniteModel V)

noncomputable def cloneOffStat (D : ℕ) (f : V → V → ℝ) : ℝ :=
  (∑ x : Copies M D,∑ y : Copies M D, if x≠y then f x.1 y.1 else 0)/(count M D:ℝ)^2

theorem cloneOffStat_eq (D : ℕ) (f : V → V → ℝ) (sym : ∀ x y, f x y = f y x) :
    cloneOffStat M D f = cloneEdgeStat M D f := by
  let g (x y : Copies M D) := f x.1 y.1
  have h (x y : Copies M D) : (if x≠y then f x.1 y.1 else 0) = extend 0 (edgeFunction g) x y := by
    by_cases e : x=y
    · subst y
      simp [extend]
    · simp [e,extend,edgeFunction_pair g (fun a b => sym a.1 b.1),g]
  unfold cloneOffStat cloneEdgeStat
  simp_rw [h]
  rw [ordered_sum]
  simp only [mul_zero,add_zero,g]

theorem cloneOffStat_tendsto (f : V → V → ℝ)
    (sym : ∀ a b, f a b = f b a) (nonneg : ∀ a b, 0 ≤ f a b) (bound : ∀ a b, f a b ≤ 1) :
    Tendsto (fun D => cloneOffStat M D f) atTop (𝓝 (pairStat M f)) := by
  simp_rw [cloneOffStat_eq _ _ _ sym]
  exact cloneEdgeStat_tendsto M f sym nonneg bound

theorem cloneColoring_pad (s : Color → ℝ) (hs : ∀ c, s c ∈ Set.Icc (0:ℝ) 1) (D : ℕ) :
    cloneColoring (M.pad s hs) D = cloneColoring M D := by
  funext e
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp e.property
  rw [show e = pair a b hab from Subtype.ext he,cloneColoring_pair]
  exact (cloneColoring_pair M D (a:=a) (b:=b) hab).symm

end Jacobson.Blowup


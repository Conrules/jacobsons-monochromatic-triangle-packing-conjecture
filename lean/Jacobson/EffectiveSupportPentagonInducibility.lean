
import Jacobson.EffectiveSupportFiniteLightRoot
import Jacobson.FiniteBlowup

/-! The induced pentagon density of finite colorings controls the five-root
factor sampled from a finite weighted cover. -/
namespace Jacobson

open Finset Filter FiniteModel FlagSampling MomentLimit
open scoped Topology

namespace Pentagon

def ColorPattern {V : Type} (color : V → V → Color) (r : Fin 5 → V) : Prop :=
  ∃ e : Equiv.Perm (Fin 5), ∀ i j, i ≠ j →
    asBool (color (r (e i)) (r (e j))) = Pentagon.red i j

private theorem separates_roots : ∀ i j : Fin 5, i ≠ j →
    ∃ k, i ≠ k ∧ j ≠ k ∧ Pentagon.red i k ≠ Pentagon.red j k := by decide

theorem ColorPattern.injective {V : Type} {color : V → V → Color}
    {r : Fin 5 → V} (h : ColorPattern color r) : Function.Injective r := by
  obtain ⟨e, h⟩ := h
  have H : Function.Injective (r ∘ e) := by
    intro i j hij
    by_contra hne
    obtain ⟨k,hik,hjk,hsep⟩ := separates_roots i j hne
    apply hsep
    change r (e i) = r (e j) at hij
    exact (h i k hik).symm.trans (hij ▸ h j k hjk)
  intro i j hij
  have he : (r ∘ e) (e.symm i) = (r ∘ e) (e.symm j) := by simpa using hij
  exact e.symm.injective (H he)

noncomputable def patternIndicator {V : Type} (color : V → V → Color)
    (r : Fin 5 → V) : ℝ := by
  classical
  exact if ColorPattern color r then 1 else 0

/-- Count ordered copies, normalized by the number of maps from five
positions. The counted maps are automatically injective. -/
noncomputable def finiteInducedDensity {V : Type} [Fintype V] (color : V → V → Color) : ℝ :=
  (∑ r : Fin 5 → V, patternIndicator color r)/(Fintype.card V:ℝ)^5

def FiniteInducibilityBound (d : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ (V : Type) [Fintype V],
    Fintype.card V ≥ N → ∀ color : V → V → Color,
    (∀ x y, color x y = color y x) → finiteInducedDensity color ≤ d+ε

end Pentagon

namespace MomentLimit

noncomputable def Example.meanPentagonDensity (S : Example) : ℝ :=
  expect (sampleMass (I := Fin 5) S) (Pentagon.patternIndicator S.model.color)

theorem Example.meanPentagonFactor_le_density (S : Example) :
    S.meanPentagonFactor ≤ S.meanPentagonDensity := by
  classical
  unfold Example.meanPentagonFactor Example.meanPentagonDensity
  apply expect_mono (fun a => Finset.prod_nonneg fun i _ => S.model.vertexMass_nonneg (a i))
  intro a
  have hb := S.model.pentagonBit_true a
  change (S.model.pentagonBit a = true ↔ Pentagon.ColorPattern S.model.color a) at hb
  cases e : S.model.pentagonBit a with
  | false =>
    have hn : ¬ Pentagon.ColorPattern S.model.color a := by simpa only [e,Bool.false_eq_true,
      false_iff] using hb
    simp [Certificate.LightPentagon.scoreFactor,Pentagon.patternIndicator,hn]
  | true =>
    have hp : Pentagon.ColorPattern S.model.color a := hb.mp e
    simpa [e,Pentagon.patternIndicator,hp] using
      (Certificate.LightPentagon.scoreFactor_box true (S.model.pentagonTupleWeight a)
        (S.model.pentagonTupleWeight_bounds a).1 (S.model.pentagonTupleWeight_bounds a).2).2

end MomentLimit

namespace Blowup

private theorem projectedTupleSum {V : Type} [Fintype V] (M : FiniteModel V) (D : ℕ)
    (f : (Fin 5 → V) → ℝ) :
    (∑ a : Fin 5 → Copies M D, f (fun i => (a i).1)) =
      ∑ r : Fin 5 → V, (∏ i : Fin 5, (multiplicity M D (r i):ℝ))*f r := by
  classical
  let e : (Fin 5 → Copies M D) ≃ Σ r : Fin 5 → V, (i : Fin 5) → Fin (multiplicity M D (r i)) :=
    { toFun := fun a => ⟨fun i => (a i).1,fun i => (a i).2⟩
      invFun := fun a i => ⟨a.1 i,a.2 i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g : (Σ r : Fin 5 → V, (i : Fin 5) → Fin (multiplicity M D (r i))) → ℝ :=
    fun a => f a.1
  change (∑ a, g (e a)) = _
  rw [Equiv.sum_comp e g,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro r _
  simp [g,Fintype.card_pi]

theorem clonePentagonDensity_tendsto (S : Example) :
    Tendsto (fun D => Pentagon.finiteInducedDensity
      (fun (a b : Copies S.model D) => S.model.color a.1 b.1))
      atTop (𝓝 S.meanPentagonDensity) := by
  classical
  let f := Pentagon.patternIndicator S.model.color
  have hPoint (D : ℕ) (a : Fin 5 → Copies S.model D) :
      Pentagon.patternIndicator (fun u v => S.model.color u.1 v.1) a =
        f (fun i => (a i).1) := rfl
  have hExpr (D : ℕ) : Pentagon.finiteInducedDensity
      (fun (a b : Copies S.model D) => S.model.color a.1 b.1) =
      ∑ r : Fin 5 → S.V, (∏ i : Fin 5, cloneMass S.model D (r i))*f r := by
    rw [Pentagon.finiteInducedDensity]
    simp only [hPoint,projectedTupleSum,sum_div]
    apply Finset.sum_congr rfl
    intro r _
    simp only [cloneMass,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,count]
    ring
  simp only [hExpr]
  unfold Example.meanPentagonDensity FlagSampling.expect sampleMass
  apply tendsto_finsetSum
  intro r _
  exact (tendsto_finsetProd _ (fun i _ => cloneMass_tendsto S.model (r i))).mul_const (f r)

end Blowup

namespace MomentLimit

theorem Example.meanPentagonFactor_le_of_inducibility (S : Example) {d : ℝ}
    (h : Pentagon.FiniteInducibilityBound d) : S.meanPentagonFactor ≤ d := by
  apply S.meanPentagonFactor_le_density.trans
  by_contra! hD
  let ε := (S.meanPentagonDensity-d)/2
  have hε : 0 < ε := by dsimp [ε]; linarith only [hD]
  obtain ⟨N,hN⟩ := h ε hε
  have hev : ∀ᶠ D in atTop, N ≤ Blowup.count S.model D := (tendsto_atTop.1 (Blowup.count_tendsto S.model)) N
  have hbound := le_of_tendsto (Blowup.clonePentagonDensity_tendsto S)
    (hev.mono fun D hD => hN (Blowup.Copies S.model D) hD _
      (fun a b => S.model.color_symm a.1 b.1))
  dsimp [ε] at hbound
  linarith only [hD,hbound]

end MomentLimit

end Jacobson


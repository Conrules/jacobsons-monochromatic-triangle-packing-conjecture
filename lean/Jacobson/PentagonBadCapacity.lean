import Jacobson.PentagonBadGain
import Mathlib.Tactic

namespace Jacobson.Pentagon.BadModel
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

variable (P : Fin 5 → Type*) [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
  [∀ i, Nonempty (P i)]
variable (B : Type*) [Fintype B] [DecidableEq B]
variable (χ : Coloring (Vertex P B))

def goodEmbedding : Good P ↪ Vertex P B := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩

def vertexLabel : Vertex P B → Option (Fin 5) :=
  Sum.elim (fun x => some x.fst) (fun _ => none)

theorem bad_good_capacity (s : ℝ) (hs : 0 < s)
    (hmin : ∀ i, s ≤ (Fintype.card (P i) : ℝ))
    (c : Color) (b : B) (i : Fin 5) (a : P i) :
    badLoad P B χ s c (badGoodEdge P B b i a) ≤ 1 := by
  apply (bad_good_load_bound P B χ s hs.le c b i a).trans
  apply (div_le_iff₀ (show (0 : ℝ) < (Fintype.card (P i) : ℝ) by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (P i)))).2
  simpa using hmin i

theorem good_good_capacity (s : ℝ) (hs : 0 < s)
    (hmin : ∀ i, s ≤ (Fintype.card (P i) : ℝ))
    (c : Color) (i j : Fin 5) (hij : i ≠ j)
    (a : P i) (b : P j) (hab : (Sigma.mk i a : Good P) ≠ Sigma.mk j b) :
    badLoad P B χ s c (goodPairEdge P B (Sigma.mk i a) (Sigma.mk j b) hab) ≤ (Fintype.card B : ℝ)/s := by
  have hprod : s^2 ≤ (Fintype.card (P i) : ℝ)*(Fintype.card (P j) : ℝ) := by
    simpa [pow_two] using mul_le_mul (hmin i) (hmin j) hs.le (by positivity)
  have hratio : s/((Fintype.card (P i) : ℝ)*(Fintype.card (P j) : ℝ)) ≤ 1/s := by
    apply (div_le_div_iff₀ (by positivity) hs).2
    simpa [pow_two] using hprod
  have hm := mul_le_mul_of_nonneg_left hratio (show (0 : ℝ) ≤ (Fintype.card B : ℝ) by positivity)
  have hbase := good_good_load_bound P B χ s hs.le c i j hij a b hab
  have hh : (Fintype.card B : ℝ)*s/((Fintype.card (P i) : ℝ)*(Fintype.card (P j) : ℝ)) ≤ (Fintype.card B : ℝ)/s := by
    simpa only [div_eq_mul_inv,one_mul,mul_assoc] using hm
  exact hbase.trans hh

theorem good_good_internal_zero (s : ℝ) (c : Color) (i : Fin 5) (a b : P i)
    (hab : (Sigma.mk i a : Good P) ≠ Sigma.mk i b) :
    badLoad P B χ s c (goodPairEdge P B (Sigma.mk i a) (Sigma.mk i b) hab) = 0 := by
  apply Finset.sum_eq_zero
  intro bad _
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro p _
  apply if_neg
  intro h
  have hh := (good_good_incident P B i i a b hab bad x p).mp h
  exact hab (congrArg (Sigma.mk i) (hh.1.1.symm.trans hh.2.1))

theorem bad_bad_zero (s : ℝ) (c : Color) (b d : B) (hbd : b ≠ d) :
    badLoad P B χ s c (badPairEdge P B b d hbd) = 0 := by
  apply Finset.sum_eq_zero
  intro bad _
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro p _
  exact if_neg (bad_bad_not_incident P B b d hbd bad x p)

theorem internal_load_zero (s : ℝ) (c : Color) (f : Edge (Vertex P B))
    (hf : ClassInternal (vertexLabel P B) f) : badLoad P B χ s c f = 0 := by
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp f.property
  have hlabel := hf x (by simp [he]) y (by simp [he])
  have hfe : f = pairEdge x y hxy := Subtype.ext he
  rw [hfe]
  cases x with
  | inl x =>
    rcases x with ⟨i,a⟩
    cases y with
    | inl y =>
      rcases y with ⟨j,b⟩
      have hij : i = j := Option.some.inj hlabel
      subst j
      exact good_good_internal_zero P B χ s c i a b (fun h => hxy (congrArg Sum.inl h))
    | inr b => simp [vertexLabel] at hlabel
  | inr b =>
    cases y with
    | inl y => simp [vertexLabel] at hlabel
    | inr d => exact bad_bad_zero P B χ s c b d (fun h => hxy (congrArg Sum.inr h))

theorem good_image_bound (s : ℝ) (hs : 0 < s)
    (hmin : ∀ i, s ≤ (Fintype.card (P i) : ℝ))
    (c : Color) (e : Edge (Good P)) :
    badLoad P B χ s c (mapEdge (goodEmbedding P B) e) ≤ (Fintype.card B : ℝ)/s := by
  obtain ⟨⟨i,a⟩,⟨j,b⟩,hab,he⟩ := card_eq_two.mp e.property
  have hm : mapEdge (goodEmbedding P B) e =
      goodPairEdge P B (Sigma.mk i a) (Sigma.mk j b) hab := by
    apply Subtype.ext
    simp [mapEdge,goodEmbedding,goodPairEdge,pairEdge,he] <;> rfl
  rw [hm]
  by_cases hij : i = j
  · subst j
    rw [good_good_internal_zero P B χ s c i a b hab]
    positivity
  · exact good_good_capacity P B χ s hs hmin c i j hij a b hab

theorem off_good_capacity (s : ℝ) (hs : 0 < s)
    (hmin : ∀ i, s ≤ (Fintype.card (P i) : ℝ))
    (c : Color) (f : Edge (Vertex P B))
    (hf : ¬ ∃ e : Edge (Good P), mapEdge (goodEmbedding P B) e = f) :
    badLoad P B χ s c f ≤ 1 := by
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp f.property
  have hfe : f = pairEdge x y hxy := Subtype.ext he
  rw [hfe]
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have h : x ≠ y := fun hh => hxy (congrArg Sum.inl hh)
      apply (hf ?_).elim
      refine ⟨pairEdge x y h,?_⟩
      apply Subtype.ext
      simp [mapEdge,goodEmbedding,pairEdge,he] <;> rfl
    | inr b =>
      rcases x with ⟨i,a⟩
      rw [pairEdge_symm]
      exact bad_good_capacity P B χ s hs hmin c b i a
  | inr b =>
    cases y with
    | inl y =>
      rcases y with ⟨i,a⟩
      exact bad_good_capacity P B χ s hs hmin c b i a
    | inr d =>
      have h : b ≠ d := fun hh => hxy (congrArg Sum.inr hh)
      rw [show pairEdge (Sum.inr b) (Sum.inr d) hxy = badPairEdge P B b d h from rfl,
        bad_bad_zero P B χ s c b d h]
      norm_num

end
end Jacobson.Pentagon.BadModel

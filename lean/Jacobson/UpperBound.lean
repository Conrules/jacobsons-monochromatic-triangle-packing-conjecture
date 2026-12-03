import Jacobson.Statement
import Jacobson.PentagonFinite
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-! The five-part construction giving the matching asymptotic upper bound. -/

namespace Jacobson

open Finset

private def crossColor (a b : Fin 5) : Color :=
  if Pentagon.red a b then .red else .blue

private theorem crossColor_symm (a b : Fin 5) : crossColor a b = crossColor b a := by
  unfold crossColor
  rw [Pentagon.red_symmetric a b]

private theorem crossColor_injective {a b c d : Fin 5}
    (h : crossColor a b = crossColor c d) : Pentagon.red a b = Pentagon.red c d := by
  unfold crossColor at h
  cases ha : Pentagon.red a b <;> cases hc : Pentagon.red c d <;> simp_all

private theorem crossColor_no_mono (a b d : Fin 5) (hab : a ≠ b) (had : a ≠ d)
    (hbd : b ≠ d) (h1 : crossColor a b = crossColor a d) :
    crossColor a b ≠ crossColor b d := by
  intro h2
  exact Pentagon.template_has_no_monochromatic_triangle a b d hab hbd had
    ⟨crossColor_injective h1, crossColor_injective h2⟩

private def pairEdge {V : Type*} [DecidableEq V] (x y : V) (h : x ≠ y) : Edge V :=
  ⟨{x, y}, card_eq_two.mpr ⟨x, y, h, rfl⟩⟩

private theorem edge_exists_pair {V : Type*} [DecidableEq V] (e : Edge V) :
    ∃ x y : V, ∃ h : x ≠ y, e = pairEdge x y h := by
  obtain ⟨x, y, h, hval⟩ := card_eq_two.mp e.property
  exact ⟨x, y, h, Subtype.ext hval⟩

private def Internal {V : Type*} [DecidableEq V] (parts : V → Fin 5) (e : Edge V) : Prop :=
  ∃ i : Fin 5, ∀ v ∈ e.val, parts v = i

private instance internalDecidable {V : Type*} [DecidableEq V] (parts : V → Fin 5)
    (e : Edge V) : Decidable (Internal parts e) := by
  unfold Internal
  infer_instance

private theorem internal_pair_iff {V : Type*} [DecidableEq V] (parts : V → Fin 5)
    (x y : V) (hxy : x ≠ y) :
    Internal parts (pairEdge x y hxy) ↔ parts x = parts y := by
  change (∃ i : Fin 5, ∀ v ∈ ({x, y} : Finset V), parts v = i) ↔ _
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨fun ⟨i, hx, hy⟩ => hx.trans hy.symm, fun h => ⟨parts y, h, rfl⟩⟩

private def CrossRed {V : Type*} [DecidableEq V] (parts : V → Fin 5) (e : Edge V) : Prop :=
  ∃ x ∈ e.val, ∃ y ∈ e.val, crossColor (parts x) (parts y) = .red

private instance crossRedDecidable {V : Type*} [DecidableEq V] (parts : V → Fin 5)
    (e : Edge V) : Decidable (CrossRed parts e) := by
  unfold CrossRed
  infer_instance

private theorem crossColor_self (a : Fin 5) : crossColor a a = .blue := by simp [crossColor, Pentagon.red_irreflexive]

private theorem crossRed_pair_iff {V : Type*} [DecidableEq V] (parts : V → Fin 5)
    (x y : V) (hxy : x ≠ y) :
    CrossRed parts (pairEdge x y hxy) ↔ crossColor (parts x) (parts y) = .red := by
  change (∃ u ∈ ({x, y} : Finset V), ∃ v ∈ ({x, y} : Finset V),
    crossColor (parts u) (parts v) = .red) ↔ _
  simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left,
    crossColor_self]
  simp [crossColor_symm (parts y) (parts x)]

private def blowupColor {V : Type*} [DecidableEq V] (parts : V → Fin 5)
    (R : Finset (Edge V)) : Coloring V :=
  fun e => if Internal parts e then (if e ∈ R then .red else .blue)
    else (if CrossRed parts e then .red else .blue)

private theorem blowupColor_cross {V : Type*} [DecidableEq V] (parts : V → Fin 5)
    (R : Finset (Edge V)) {x y : V} (hxy : x ≠ y) (hd : parts x ≠ parts y) :
    blowupColor parts R (pairEdge x y hxy) = crossColor (parts x) (parts y) := by
  simp only [blowupColor, internal_pair_iff, if_neg hd, crossRed_pair_iff]
  cases crossColor (parts x) (parts y) <;> simp

private theorem mono_has_internal {V : Type*} [DecidableEq V] (parts : V → Fin 5)
    (R : Finset (Edge V)) {c : Color} {t : Triangle V}
    (ht : Monochromatic (blowupColor parts R) c t) :
    ∃ e : Edge V, Incident e t ∧ Internal parts e := by
  classical
  by_contra! h
  obtain ⟨x, y, z, hxy, hxz, hyz, htval⟩ := card_eq_three.mp t.property
  have ixy : Incident (pairEdge x y hxy) t := by
    change ({x, y} : Finset V) ⊆ t.val
    rw [htval]
    simp [insert_subset_iff]
  have ixz : Incident (pairEdge x z hxz) t := by
    change ({x, z} : Finset V) ⊆ t.val
    rw [htval]
    simp [insert_subset_iff]
  have iyz : Incident (pairEdge y z hyz) t := by
    change ({y, z} : Finset V) ⊆ t.val
    rw [htval]
    simp
  have dxy := fun he => h _ ixy ((internal_pair_iff parts x y hxy).mpr he)
  have dxz := fun he => h _ ixz ((internal_pair_iff parts x z hxz).mpr he)
  have dyz := fun he => h _ iyz ((internal_pair_iff parts y z hyz).mpr he)
  have cxy := ht _ ixy
  have cxz := ht _ ixz
  have cyz := ht _ iyz
  rw [blowupColor_cross parts R hxy dxy] at cxy
  rw [blowupColor_cross parts R hxz dxz] at cxz
  rw [blowupColor_cross parts R hyz dyz] at cyz
  exact crossColor_no_mono _ _ _ dxy dxz dyz (cxy.trans cxz.symm) (cxy.trans cyz.symm)

private def internalEdges {V : Type*} [Fintype V] [DecidableEq V] (parts : V → Fin 5) :
    Finset (Edge V) := univ.filter (Internal parts)

private theorem packing_card_le_support {V : Type*} [Fintype V] [DecidableEq V]
    {χ : Coloring V} {c : Color} {P : Finset (Triangle V)} (hp : IsPacking χ c P)
    (R : Finset (Edge V)) (hR : ∀ t ∈ P, ∃ e ∈ R, Incident e t) :
    P.card ≤ R.card := by
  classical
  let f (t : ↥P) : ↥R := ⟨(hR t.val t.property).choose, (hR t.val t.property).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro s t heq
    apply Subtype.ext
    have hs := (hR s.val s.property).choose_spec.2
    have ht := (hR t.val t.property).choose_spec.2
    have he : (hR s.val s.property).choose = (hR t.val t.property).choose :=
      congrArg Subtype.val heq
    rw [← he] at ht
    exact hp.2 s.property t.property hs ht
  simpa using Fintype.card_le_of_injective f hf

private theorem blowup_packing_card {V : Type*} [Fintype V] [DecidableEq V]
    (parts : V → Fin 5) (R : Finset (Edge V))
    {c : Color} {P : Finset (Triangle V)} (hp : IsPacking (blowupColor parts R) c P) :
    P.card ≤ if c = .red then R.card else (internalEdges parts \ R).card := by
  cases c with
  | red =>
      simp
      apply packing_card_le_support hp R
      intro t ht
      obtain ⟨e, hi, hint⟩ := mono_has_internal parts R (hp.1 t ht)
      have hc := hp.1 t ht e hi
      simp only [blowupColor, if_pos hint] at hc
      split at hc
      · exact ⟨e, ‹e ∈ R›, hi⟩
      · cases hc
  | blue =>
      simp
      apply packing_card_le_support hp (internalEdges parts \ R)
      intro t ht
      obtain ⟨e, hi, hint⟩ := mono_has_internal parts R (hp.1 t ht)
      have hc := hp.1 t ht e hi
      simp only [blowupColor, if_pos hint] at hc
      split at hc
      · cases hc
      · exact ⟨e, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hint⟩, ‹e ∉ R›⟩, hi⟩

end Jacobson


namespace Jacobson

open Finset

private def part (n : ℕ) (v : Fin n) : Fin 5 :=
  ⟨v.val % 5, Nat.mod_lt _ (by decide)⟩

private def fibre (n : ℕ) (i : Fin 5) : Finset (Fin n) :=
  univ.filter (fun v => part n v = i)

private theorem fibre_card_le (n : ℕ) (i : Fin 5) : (fibre n i).card ≤ (n + 4) / 5 := by
  have bound (v : Fin n) : v.val / 5 < (n + 4) / 5 := by
    have hv := v.isLt
    omega
  let f (v : Fin n) : Fin ((n + 4) / 5) := ⟨v.val / 5, bound v⟩
  have hinj : Set.InjOn f (fibre n i) := by
    intro u hu v hv huv
    have hu' : part n u = i := (mem_filter.mp hu).2
    have hv' : part n v = i := (mem_filter.mp hv).2
    have heq : u.val % 5 = v.val % 5 := congrArg Fin.val (hu'.trans hv'.symm)
    have hdiv : u.val / 5 = v.val / 5 := congrArg Fin.val huv
    apply Fin.ext
    omega
  simpa using card_le_card_of_injOn f (fun _ _ => mem_univ _) hinj

private theorem internalEdges_card_le (n : ℕ) :
    (internalEdges (part n)).card ≤ 5 * ((n + 4) / 5).choose 2 := by
  let s (i : Fin 5) : Finset (Finset (Fin n)) := (fibre n i).powersetCard 2
  have hs : Set.MapsTo (fun e : Edge (Fin n) => e.val)
      (internalEdges (part n)) ((univ : Finset (Fin 5)).biUnion s) := by
    intro e he
    obtain ⟨i, hi⟩ := (mem_filter.mp he).2
    refine mem_biUnion.mpr ⟨i, mem_univ _, mem_powersetCard.mpr ⟨?_, e.property⟩⟩
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _, hi v hv⟩
  calc
    (internalEdges (part n)).card ≤ ((univ : Finset (Fin 5)).biUnion s).card :=
      card_le_card_of_injOn Subtype.val hs (fun _ _ _ _ h => Subtype.ext h)
    _ ≤ ∑ i : Fin 5, (s i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin 5, ((n + 4) / 5).choose 2 := by
      apply sum_le_sum
      intro i _
      rw [show (s i).card = ((fibre n i).card).choose 2 from card_powersetCard _ _]
      exact Nat.choose_mono 2 (fibre_card_le n i)
    _ = _ := by simp

/-- A balanced five-part construction for every finite size. The additive bound is uniform. -/
theorem fivePart_finite_upper (n : ℕ) :
    ∃ χ : Coloring (Fin n), ∀ c : Color, ∀ P : Finset (Triangle (Fin n)),
      IsPacking χ c P → (P.card : ℝ) ≤ (n : ℝ)^2 / 20 + (n : ℝ) / 2 + 3 := by
  let m := (n + 4) / 5
  let I := internalEdges (part n)
  have hI : I.card ≤ 5 * m.choose 2 := internalEdges_card_le n
  obtain ⟨R, hR, hc⟩ :=
    exists_subset_card_eq (s := I) (Nat.div_le_self I.card 2)
  refine ⟨blowupColor (part n) R, ?_⟩
  intro c P hP
  have hp := blowup_packing_card (part n) R hP
  have hhalf : 2 * P.card ≤ I.card + 1 := by
    cases c with
    | red =>
        have h := Nat.mul_div_le I.card 2
        simp at hp
        omega
    | blue =>
        simp [show internalEdges (part n) = I from rfl] at hp
        rw [card_sdiff_of_subset hR, hc] at hp
        omega
  have hchoose : 2 * m.choose 2 ≤ m * m := by
    rw [Nat.choose_two_right]
    calc
      2 * (m * (m - 1) / 2) ≤ m * (m - 1) := by omega
      _ ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le _ _)
  have hmr : (m : ℝ) ≤ (n : ℝ) / 5 + 1 := by
    have hmn : m * 5 ≤ n + 4 := Nat.div_mul_le_self _ _
    have hmn' : (m : ℝ) * 5 ≤ (n : ℝ) + 4 := by exact_mod_cast hmn
    linarith
  have hprod : (m : ℝ)^2 ≤ ((n : ℝ) / 5 + 1)^2 := by
    apply sq_le_sq'
    · have hn : (0 : ℝ) ≤ n := by positivity
      have hm : (0 : ℝ) ≤ m := by positivity
      linarith
    · exact hmr
  have hhalf' : 2 * (P.card : ℝ) ≤ (I.card : ℝ) + 1 := by exact_mod_cast hhalf
  have hI' : (I.card : ℝ) ≤ 5 * (m.choose 2 : ℝ) := by exact_mod_cast hI
  have hchoose' : 2 * (m.choose 2 : ℝ) ≤ (m : ℝ) * m := by exact_mod_cast hchoose
  nlinarith

theorem jacobson_upper_bound : JacobsonUpperBound := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε + 1)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ n := by
    have : (0 : ℝ) < 4 / ε := by positivity
    linarith
  have h4 : 4 ≤ ε * (n : ℝ) := by
    have hdiv : 4 / ε ≤ (n : ℝ) := by linarith
    linarith [(div_le_iff₀ hε).mp hdiv]
  have herror : (n : ℝ) / 2 + 3 ≤ ε * (n : ℝ)^2 := by
    have hmul := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ n by positivity)
    nlinarith
  obtain ⟨χ, hχ⟩ := fivePart_finite_upper n
  refine ⟨χ, fun c P hp => ?_⟩
  have hcard := hχ c P hp
  nlinarith

end Jacobson



import Jacobson.FiniteEmbedding
import AlonKim.Reduction
import Mathlib.Algebra.Order.Floor.Semiring

/-! The labelled multihypergraph of a fractional triangle packing.
A pair of distinct graph edges determines at most one triangle, so the
codegree of the copied instance is bounded by the largest multiplicity. -/
namespace Jacobson.Rounding

open Finset AlonKim
variable {V : Type} [Fintype V] [DecidableEq V]

private theorem triangle_edge_card (t : Triangle V) : (triangleEdges t).card = 3 := by
  let targets := t.val.powersetCard 2
  have h : (triangleEdges t).image Subtype.val = targets := by
    ext s
    simp only [mem_image, mem_triangleEdges, targets, mem_powersetCard]
    exact ⟨fun ⟨e, he, heq⟩ => heq ▸ ⟨he, e.property⟩,
      fun ⟨hs,hc⟩ => ⟨⟨s,hc⟩, hs, rfl⟩⟩
  have heq := congrArg Finset.card h
  rwa [card_image_of_injective _ Subtype.val_injective, card_powersetCard, t.property] at heq

omit [Fintype V] in
private theorem common_pair_determines_triangle {e f : Edge V} (hne : e ≠ f)
    {s t : Triangle V} (hes : Incident e s) (hfs : Incident f s)
    (het : Incident e t) (hft : Incident f t) : s = t := by
  have hs : e.val ∪ f.val ⊆ s.val := union_subset hes hfs
  have ht : e.val ∪ f.val ⊆ t.val := union_subset het hft
  have hc : 3 ≤ (e.val ∪ f.val).card := by
    by_contra! hd
    have he : e.val ⊆ e.val ∪ f.val := subset_union_left
    have hf : f.val ⊆ e.val ∪ f.val := subset_union_right
    have ea : e.val = e.val ∪ f.val := eq_of_subset_of_card_le he (by rw [e.property]; omega)
    have fa : f.val = e.val ∪ f.val := eq_of_subset_of_card_le hf (by rw [f.property]; omega)
    exact hne (Subtype.ext (ea.trans fa.symm))
  apply Subtype.ext
  exact (eq_of_subset_of_card_le hs (by rw [s.property]; exact hc)).symm.trans
    (eq_of_subset_of_card_le ht (by rw [t.property]; exact hc))

private abbrev Copy (m : Triangle V → ℕ) := (t : Triangle V) × Fin (m t)

private noncomputable def tri (m : Triangle V → ℕ)
    (e : Fin (Fintype.card (Copy m))) : Triangle V :=
  ((Fintype.equivFin (Copy m)).symm e).1

private noncomputable def copied (m : Triangle V → ℕ) :
    MultiHypergraph (Fintype.card (Copy m)) (Edge V) where
  vertices e := (triangleEdges (tri m e)).toList
  nodup _ := nodup_toList _
  nonempty e := by
    intro h
    have hl := congrArg List.length h
    simp [triangle_edge_card] at hl

private theorem incidence_copy (m : Triangle V → ℕ) (i : Fin (Fintype.card (Copy m)))
    (e : Edge V) : e ∈ (copied m).vertices i ↔ Incident e (tri m i) := by
  simp [copied]

private theorem count_copies (m : Triangle V → ℕ) (p : Triangle V → Prop) [DecidablePred p] :
    (List.finRange (Fintype.card (Copy m))).countP (fun i => decide (p (tri m i))) =
      ∑ t, if p t then m t else 0 := by
  classical
  rw [← (List.nodup_finRange _).card_eq_countP, List.toFinset_finRange]
  simp only [card_eq_sum_ones, sum_filter]
  change (∑ i, if p (tri m i) then (1:ℕ) else 0) = _
  rw [← (Fintype.equivFin (Copy m)).sum_comp]
  simp only [tri,Equiv.symm_apply_apply,Fintype.sum_sigma]
  apply sum_congr rfl
  intro t _
  by_cases h : p t <;> simp [h]

private theorem degree_copy (m : Triangle V → ℕ) (e : Edge V) :
    (copied m).degree e = ∑ t ∈ edgeTriangles e, m t := by
  unfold MultiHypergraph.degree
  simp only [incidence_copy]
  simpa [edgeTriangles, sum_filter] using count_copies m (Incident e)

private theorem codegree_copy (m : Triangle V → ℕ) {e f : Edge V} (hef : e ≠ f)
    {D : ℝ} (hm : ∀ t, (m t : ℝ) ≤ D) (hD : 0 ≤ D) :
    ((copied m).codegree e f : ℝ) ≤ D := by
  classical
  unfold MultiHypergraph.codegree
  simp only [incidence_copy]
  rw [count_copies m (fun t => Incident e t ∧ Incident f t)]
  by_cases h : ∃ t, Incident e t ∧ Incident f t
  · obtain ⟨s,hs,hs'⟩ := h
    rw [sum_eq_single s]
    · simpa [hs,hs'] using hm s
    · intro t _ hts
      have hnone : ¬ (Incident e t ∧ Incident f t) := by
        rintro ⟨ht,ht'⟩
        exact hts (common_pair_determines_triangle hef ht ht' hs hs')
      simp [hnone]
    · simp
  · have hnone (t : Triangle V) : ¬ (Incident e t ∧ Incident f t) := fun ht => h ⟨t,ht⟩
    simpa [hnone] using hD

private theorem fiber_packing {χ : Coloring V} {c : Color} (m : Triangle V → ℕ)
    (hm : ∀ t, 0 < m t → Monochromatic χ c t) {q : ℕ}
    (paint : Fin (Fintype.card (Copy m)) → Fin q) (hp : (copied m).Proper paint) (j : Fin q) :
    ∃ S : Finset (Triangle V), IsPacking χ c S ∧
       S.card = (univ.filter fun i => paint i = j).card := by
  classical
  let F := univ.filter fun i => paint i = j
  have inj (i : Fin (Fintype.card (Copy m))) (hi : i ∈ F)
      (k : Fin (Fintype.card (Copy m))) (hk : k ∈ F) (he : tri m i = tri m k) : i = k := by
    obtain ⟨e,he'⟩ := triangle_has_edge (tri m i)
    by_contra h
    exact hp h ⟨e,(incidence_copy ..).mpr he',(incidence_copy ..).mpr (he ▸ he')⟩
      ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)
  refine ⟨F.image (tri m),⟨?_,?_⟩,card_image_of_injOn inj⟩
  · rintro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact hm _ (Nat.zero_lt_of_lt (((Fintype.equivFin (Copy m)).symm i).2.isLt))
  · intro s hs t ht e hes het
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    by_contra! h
    exact hp (fun he => h (congrArg (tri m) he))
      ⟨e,(incidence_copy ..).mpr hes,(incidence_copy ..).mpr het⟩
      ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)

omit [DecidableEq V] in
private theorem max_packing (χ : Coloring V) (c : Color) :
    ∃ P : Finset (Triangle V), IsPacking χ c P ∧
      ∀ Q : Finset (Triangle V), IsPacking χ c Q → Q.card ≤ P.card := by
  classical
  let F : Finset (Finset (Triangle V)) := univ.filter (IsPacking χ c)
  have hne : F.Nonempty := ⟨∅, by simp [F,IsPacking]⟩
  obtain ⟨P,hP,hmax⟩ := F.exists_max_image Finset.card hne
  exact ⟨P,(mem_filter.mp hP).2,fun Q hQ => hmax Q (mem_filter.mpr ⟨mem_univ _,hQ⟩)⟩

set_option maxHeartbeats 2000000 in
/-- Kahn's rank-three theorem rounds a triangle packing with sufficiently
small individual weights. The admissible upper bound depends only on α. -/
theorem small_weight_rounding (K : Reduction.Kahn 3) (α : ℚ) (hα : 0 < α) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
      (χ : Coloring V) (c : Color) (x : Triangle V → ℝ),
      IsFractionalPacking χ c x → (∀ t, x t ≤ ξ) →
      ∃ P : Finset (Triangle V), IsPacking χ c P ∧ packingMass x ≤ (1+(α:ℝ))*P.card := by
  classical
  obtain ⟨ξ,hξ,d₀,kahn⟩ := K α hα
  refine ⟨ξ,by exact_mod_cast hξ,?_⟩
  intro V _ _ χ c x hx hcap
  obtain ⟨P,hP,hmax⟩ := max_packing χ c
  refine ⟨P,hP,?_⟩
  by_contra! hl
  let g := packingMass x-(1+(α:ℝ))*P.card
  have hg : 0 < g := sub_pos.mpr hl
  obtain ⟨D₀,hD₀⟩ := exists_nat_gt ((Fintype.card (Triangle V):ℝ)/g)
  let D := max 1 (max d₀ D₀)
  have hDpos : 0 < D := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
  have hDR : 0 < (D:ℝ) := by exact_mod_cast hDpos
  have hDN : (d₀:ℚ) ≤ (D:ℚ) := by
    exact_mod_cast ((le_max_left d₀ D₀).trans (le_max_right 1 _))
  have hDF : (Fintype.card (Triangle V):ℝ) < (D:ℝ)*g := by
    have hm : D₀ ≤ D := (le_max_right _ _).trans (le_max_right ..)
    exact (div_lt_iff₀ hg).mp (hD₀.trans_le (by exact_mod_cast hm))
  let m (t : Triangle V) : ℕ := ⌊(D:ℝ)*x t⌋₊
  have hf (t : Triangle V) : (m t:ℝ) ≤ (D:ℝ)*x t := Nat.floor_le (mul_nonneg hDR.le (hx.1 t))
  have hm (t : Triangle V) (ht : 0 < m t) : Monochromatic χ c t := by
    apply hx.2.1 t
    have h : (0:ℝ) < m t := by exact_mod_cast ht
    exact pos_of_mul_pos_right (h.trans_le (hf t)) hDR.le
  have hdeg : Reduction.DegreeRatLE (copied m) (D:ℚ) := by
    intro e
    have he : ((copied m).degree e : ℝ) ≤ D := by
      rw [degree_copy, Nat.cast_sum]
      calc
        _ ≤ ∑ t ∈ edgeTriangles e, (D:ℝ)*x t := sum_le_sum fun t _ => hf t
        _ ≤ _ := by simpa [← mul_sum] using mul_le_mul_of_nonneg_left (hx.2.2 e) hDR.le
    exact_mod_cast he
  have hcod : Reduction.CodegreeRatLE (copied m) (ξ*(D:ℚ)) := by
    intro e f hef
    have h : ((copied m).codegree e f : ℝ) ≤ (ξ:ℝ)*(D:ℝ) := codegree_copy m hef
      (fun t => (hf t).trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left (hcap t) hDR.le))
      (mul_nonneg (by exact_mod_cast hξ.le) hDR.le)
    exact_mod_cast h
  have hrank : (copied m).RankLE 3 := by
    intro i
    simp [copied, triangle_edge_card]
  obtain ⟨q,hq,paint,hproper⟩ := kahn (copied m) D hDN hrank hdeg hcod
  have fiber (j : Fin q) : (univ.filter fun i => paint i = j).card ≤ P.card := by
    obtain ⟨S,hS,he⟩ := fiber_packing m hm paint hproper j
    exact he ▸ hmax S hS
  have hcount : Fintype.card (Copy m) ≤ q*P.card := by
    calc
      Fintype.card (Copy m) = ∑ j : Fin q, (univ.filter fun i => paint i = j).card := by
        simpa only [card_univ,Fintype.card_fin] using
          (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := paint) (fun _ _ => mem_univ _))
      _ ≤ ∑ _j : Fin q, P.card := sum_le_sum fun j _ => fiber j
      _ = _ := by simp
  have hcast : (q:ℝ) ≤ (1+(α:ℝ))*(D:ℝ) := by exact_mod_cast hq
  have hsum : (∑ t, (m t:ℝ)) ≤ (1+(α:ℝ))*(D:ℝ)*(P.card:ℝ) := by
    have he : Fintype.card (Copy m) = ∑ t, m t := by simp
    rw [he] at hcount
    exact (by exact_mod_cast hcount : (∑ t, (m t:ℝ)) ≤ (q:ℝ)*P.card).trans
      (mul_le_mul_of_nonneg_right hcast (Nat.cast_nonneg _))
  have hfloor (t : Triangle V) : (D:ℝ)*x t ≤ (m t:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have htotal : (D:ℝ)*packingMass x ≤ (∑ t, (m t:ℝ)) + Fintype.card (Triangle V) := by
    simpa [mul_sum,packingMass,sum_add_distrib] using
      (sum_le_sum fun t (_ : t ∈ (univ : Finset (Triangle V))) => hfloor t)
  dsimp [g] at hDF
  linarith only [hDF,htotal,hsum,
    show (D:ℝ)*(packingMass x-(1+(α:ℝ))*P.card) =
      D*packingMass x - (1+(α:ℝ))*D*P.card by ring]

end Jacobson.Rounding

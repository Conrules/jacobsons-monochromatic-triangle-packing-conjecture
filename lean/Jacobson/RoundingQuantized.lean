import Jacobson.RoundingTypedRemoval
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Choose.Bounds

/-! Discretize edge weights only for the removal argument. The original
fractional weights and the resulting feasible cover remain real-valued. -/
namespace Jacobson.Rounding

open Finset FiniteEmbedding
variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem edge_count_le : Fintype.card (Edge V) ≤ Fintype.card V ^ 2 :=
  (Fintype.card_finset_len 2).le.trans (Nat.choose_le_pow _ _)

theorem packing_mass_le_square {χ : Coloring V} {c : Color} {x : Triangle V → ℝ}
    (hx : IsFractionalPacking χ c x) : packingMass x ≤ (Fintype.card V:ℝ)^2 := by
  let y (e : Edge V) : ℝ := if χ e = c then 1 else 0
  have hy : IsFractionalCover χ c y := by
    refine ⟨fun e => by unfold y; split <;> norm_num,fun e he => if_neg he,?_⟩
    intro t ht
    obtain ⟨e,he⟩ := triangle_has_edge t
    have h1 : y e = 1 := if_pos (ht e he)
    rw [← h1]
    exact single_le_sum (fun f (_ : f ∈ triangleEdges t) => by unfold y; split <;> norm_num)
      (mem_triangleEdges.mpr he)
  refine (packingMass_le_coverMass hx hy).trans ?_
  calc
    coverMass y ≤ ∑ _ : Edge V, (1:ℝ) := by
      exact sum_le_sum fun e _ => by unfold y; split <;> norm_num
    _ = (Fintype.card (Edge V):ℝ) := by simp
    _ ≤ _ := by exact_mod_cast (edge_count_le (V := V))

omit [Fintype V] in
private theorem p01_ne_p02 {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    pair x y hxy ≠ pair x z hxz := by
  intro h
  have hy : y ∈ (pair x y hxy).val := by simp [pair]
  rw [h] at hy
  simp [pair,hxy.symm,hyz] at hy

omit [Fintype V] in
private theorem p01_ne_p12 {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    pair x y hxy ≠ pair y z hyz := by
  intro h
  have hx : x ∈ (pair x y hxy).val := by simp [pair]
  rw [h] at hx
  simp [pair,hxy,hxz] at hx

omit [Fintype V] in
private theorem p02_ne_p12 {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    pair x z hxz ≠ pair y z hyz := by
  intro h
  have hx : x ∈ (pair x z hxz).val := by simp [pair]
  rw [h] at hx
  simp [pair,hxy,hxz] at hx

private theorem sum_three {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (f : Edge V → ℝ) :
    (∑ e ∈ triangleEdges (triple hxy hxz hyz), f e) =
      f (pair x y hxy) + f (pair x z hxz) + f (pair y z hyz) := by
  classical
  rw [three_edges,sum_insert,sum_insert,sum_singleton]
  · ring
  · simp [p02_ne_p12 hxy hxz hyz]
  · simp [p01_ne_p02 hxy hxz hyz,p01_ne_p12 hxy hxz hyz]

private theorem three_total {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : Edge (Fin 3) → ℝ) : (∑ e, f e) =
      f (pair i j hij) + f (pair i k hik) + f (pair j k hjk) := by
  classical
  have he : (triple hij hik hjk).val = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [(triple hij hik hjk).property]
    simp
  have hfull : triangleEdges (triple hij hik hjk) = univ := by
    ext e
    simp [Incident,he]
  simpa only [hfull] using sum_three hij hik hjk f

private noncomputable def rounded (Q : ℕ) (y : Edge V → ℝ) (hy : ∀ e, y e ∈ Set.Icc (0:ℝ) 1)
    (e : Edge V) : Fin (Q+1) :=
  ⟨⌊(Q:ℝ)*y e⌋₊,Nat.lt_succ_of_le (by
    have h := Nat.floor_le (mul_nonneg (Nat.cast_nonneg Q) (hy e).1)
    have hu := mul_le_mul_of_nonneg_left (hy e).2 (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)
    have hn : (↑⌊(Q:ℝ)*y e⌋₊ : ℝ) ≤ Q := h.trans (by simpa only [mul_one] using hu)
    exact_mod_cast hn)⟩

private noncomputable def decoded (Q : ℕ) (a : Fin (Q+1)) : ℝ := (a.val:ℝ)/Q

omit [Fintype V] [DecidableEq V] in
private theorem interval_round {Q : ℕ} (hQ : 0 < Q) (y : Edge V → ℝ)
    (hy : ∀ e, y e ∈ Set.Icc (0:ℝ) 1) (e : Edge V) :
    decoded Q (rounded Q y hy e) ≤ y e ∧ y e ≤ decoded Q (rounded Q y hy e) + 1/Q := by
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  change (↑⌊(Q:ℝ)*y e⌋₊:ℝ)/Q ≤ y e ∧ _ 
  refine ⟨(div_le_iff₀ hq).mpr (by simpa [mul_comm] using Nat.floor_le (mul_nonneg hq.le (hy e).1)),?_⟩
  change y e ≤ (↑⌊(Q:ℝ)*y e⌋₊:ℝ)/Q + 1/Q
  rw [← add_div,le_div_iff₀ hq,mul_comm]
  exact (Nat.lt_floor_add_one _).le

private theorem sum_rounded {Q : ℕ} (hQ : 0 < Q) (y : Edge V → ℝ)
    (hy : ∀ e, y e ∈ Set.Icc (0:ℝ) 1) (t : Triangle V) :
    let sy := ∑ e ∈ triangleEdges t, y e
    let sr := ∑ e ∈ triangleEdges t, decoded Q (rounded Q y hy e)
    sr ≤ sy ∧ sy ≤ sr + 3/Q := by
  obtain ⟨x,y',z,hxy,hxz,hyz,ht⟩ := card_eq_three.mp t.property
  have he : t = triple hxy hxz hyz := Subtype.ext ht
  simp only [he,sum_three]
  have a := interval_round hQ y hy (pair x y' hxy)
  have b := interval_round hQ y hy (pair x z hxz)
  have d := interval_round hQ y hy (pair y' z hyz)
  exact ⟨by linarith [a.1,b.1,d.1],by linarith only [a.2,b.2,d.2,show (3:ℝ)/Q = 1/Q+1/Q+1/Q by ring]⟩

private theorem rounded_lift {Q : ℕ} {χ : Coloring V} {c : Color}
    {tag : Edge V → Fin (Q+1)} {b : Pattern (Q+1)}
    {x y z : V × Fin 3} (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1)
    (ha : (typedGraph χ c tag b).Adj x y) (hb : (typedGraph χ c tag b).Adj x z)
    (hc : (typedGraph χ c tag b).Adj y z) :
    Monochromatic χ c (triple hxy hxz hyz) ∧
      (∑ e ∈ triangleEdges (triple hxy hxz hyz), decoded Q (tag e)) = ∑ e, decoded Q (b e) := by
  obtain ⟨_,dxy,ca,ta⟩ := ha
  obtain ⟨_,dxz,cb,tb⟩ := hb
  obtain ⟨_,dyz,cc,tc⟩ := hc
  refine ⟨?_,?_⟩
  · intro e he
    have h := mem_triangleEdges.mpr he
    rw [three_edges] at h
    rcases (by simpa only [mem_insert,mem_singleton] using h :
      e = _ ∨ e = _ ∨ e = _) with rfl|rfl|rfl
    · exact ca
    · exact cb
    · exact cc
  · rw [sum_three,three_total dxy dxz dyz,ta,tb,tc]

private theorem pattern_of_triangle {Q : ℕ} (χ : Coloring V) (c : Color)
    (tag : Edge V → Fin (Q+1)) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hm : Monochromatic χ c (triple hxy hxz hyz)) :
    ∃ b : Pattern (Q+1), (typedGraph χ c tag b).Adj (x,0) (y,1) ∧
      (typedGraph χ c tag b).Adj (x,0) (z,2) ∧
      (typedGraph χ c tag b).Adj (y,1) (z,2) := by
  let a := pair (0 : Fin 3) 1 (by decide)
  let d := pair (0 : Fin 3) 2 (by decide)
  let g := pair (1 : Fin 3) 2 (by decide)
  have hda : d ≠ a := by decide
  have hga : g ≠ a := by decide
  have hgd : g ≠ d := by decide
  let b (e : Edge (Fin 3)) :=
    if e=a then tag (pair x y hxy) else
    if e=d then tag (pair x z hxz) else tag (pair y z hyz)
  refine ⟨b,⟨hxy,by change (0:Fin 3) ≠ 1; decide,?_,?_⟩,
    ⟨hxz,by change (0:Fin 3) ≠ 2; decide,?_,?_⟩,⟨hyz,by change (1:Fin 3) ≠ 2; decide,?_,?_⟩⟩
  all_goals try (apply hm; simp [pair,triple,Incident])
  · change _ = b a
    simp [b]
  · change _ = b d
    simp [b,hda]
  · change _ = b g
    simp [b,hga,hgd]

set_option maxHeartbeats 1000000 in
/-- Removing few edges meets every below-threshold monochromatic triangle
whose rounded sum is small, uniformly over all real edge weights. -/
theorem remove_bad_rounded (Q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {V : Type} [Fintype V] [DecidableEq V],
      0 < Fintype.card V → ∀ (χ : Coloring V) (c : Color)
      (tag : Edge V → Fin (Q+1)) (a : ℝ),
      let B := univ.filter fun t : Triangle V =>
        Monochromatic χ c t ∧ (∑ e ∈ triangleEdges t, decoded Q (tag e)) < a
      (B.card:ℝ) < κ * (Fintype.card V:ℝ)^3 →
      ∃ F : Finset (Edge V), (F.card:ℝ) ≤ ε * (Fintype.card V:ℝ)^2 ∧
        ∀ t ∈ B, ∃ e ∈ triangleEdges t, e ∈ F := by
  classical
  obtain ⟨κ,hκ,remove⟩ := typed_triangle_removal (Q+1) hε
  refine ⟨κ,hκ,?_⟩
  intro V _ _ hn χ c tag a B hs
  let bad (b : Pattern (Q+1)) := (∑ e, decoded Q (b e)) < a
  have hB (b : Pattern (Q+1)) (hb : bad b) (x y z : V × Fin 3)
      (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1)
      (ha : (typedGraph χ c tag b).Adj x y) (hb' : (typedGraph χ c tag b).Adj x z)
      (hc : (typedGraph χ c tag b).Adj y z) : triple hxy hxz hyz ∈ B := by
    obtain ⟨mono,he⟩ := rounded_lift hxy hxz hyz ha hb' hc
    exact mem_filter.mpr ⟨mem_univ _,mono,he ▸ hb⟩
  obtain ⟨F,hF,hh⟩ := remove hn χ c tag bad B hs hB
  refine ⟨F,hF,?_⟩
  intro t ht
  obtain ⟨mono,hbad⟩ := (mem_filter.mp ht).2
  obtain ⟨x,y,z,hxy,hxz,hyz,ht'⟩ := card_eq_three.mp t.property
  have he : t = triple hxy hxz hyz := Subtype.ext ht'
  subst t
  obtain ⟨b,hb₁,hb₂,hb₃⟩ := pattern_of_triangle χ c tag hxy hxz hyz mono
  have hw := (rounded_lift hxy hxz hyz hb₁ hb₂ hb₃).2
  have hb : bad b := by
    change (∑ e, decoded Q (b e)) < a
    rwa [← hw]
  rcases hh b hb (x,0) (y,1) (z,2) hxy hxz hyz hb₁ hb₂ hb₃ with h|h|h
  · exact ⟨_,by rw [three_edges]; simp,h⟩
  · exact ⟨_,by rw [three_edges]; simp,h⟩
  · exact ⟨_,by rw [three_edges]; simp,h⟩


set_option maxHeartbeats 1700000 in
/-- A soft cover whose total penalty is O(n²) can be repaired with
arbitrarily small o(n²)-scale cost. The threshold is uniform over all
colorings and all real soft covers. -/
theorem repair_soft_cover (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (χ : Coloring (Fin n)) (c : Color)
      (y : Edge (Fin n) → ℝ) (z : Triangle (Fin n) → ℝ),
      (∀ e, y e ∈ Set.Icc (0:ℝ) 1) → (∀ t, 0 ≤ z t) →
      (∀ t, Monochromatic χ c t → 1 ≤ (∑ e ∈ triangleEdges t, y e) + z t) →
      δ*(∑ t, z t) ≤ (n:ℝ)^2 →
      ∃ w, IsFractionalCover χ c w ∧ coverMass w ≤ coverMass y + ε*(n:ℝ)^2 := by
  classical
  let η := ε/2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨Q,hQ⟩ := exists_nat_gt (6/η)
  have hQr : (0:ℝ) < Q := (by positivity : 0 < 6/η).trans hQ
  have hQn : 0 < Q := by exact_mod_cast hQr
  have hgap : 3/(Q:ℝ) < η/2 := by
    apply (div_lt_iff₀ hQr).mpr
    have h := (div_lt_iff₀ hη).mp hQ
    linarith only [h,show (Q:ℝ)*η = 2*(η/2*Q) by ring]
  obtain ⟨κ,hκ,hrem⟩ := remove_bad_rounded Q hη
  obtain ⟨N,hN⟩ := exists_nat_gt (2/(η*δ*κ))
  refine ⟨N,?_⟩
  intro n hn χ c y z hy hz hcover hmass
  have hnR : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hnP : 0 < (n:ℝ) := by
    exact (by positivity : 0 < 2/(η*δ*κ)).trans (hN.trans_le hnR)
  have hNN : 0 < Fintype.card (Fin n) := by
    simpa using (show 0 < n by exact_mod_cast hnP)
  let tag := rounded Q y hy
  let B := univ.filter fun t : Triangle (Fin n) =>
    Monochromatic χ c t ∧ (∑ e ∈ triangleEdges t, decoded Q (tag e)) < 1-η
  have hpen (t : Triangle (Fin n)) (ht : t ∈ B) : η/2 ≤ z t := by
    obtain ⟨hmono,hlow⟩ := (mem_filter.mp ht).2
    have hb := (sum_rounded hQn y hy t).2
    change (∑ e ∈ triangleEdges t, y e) ≤ (∑ e ∈ triangleEdges t, decoded Q (tag e)) + 3/Q at hb
    linarith only [hlow,hb,hgap,hcover t hmono]
  have hcount₁ : (B.card:ℝ)*(η/2) ≤ ∑ t, z t := by
    calc
      _ = ∑ _t ∈ B, η/2 := by simp
      _ ≤ ∑ t ∈ B, z t := sum_le_sum hpen
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => hz t
  have hpenPos : 0 < δ*(η/2) := mul_pos hδ (by positivity)
  have hB : (B.card:ℝ) < κ*(n:ℝ)^3 := by
    have hsmall := (div_lt_iff₀ (by positivity : 0 < η*δ*κ)).mp (hN.trans_le hnR)
    have hsmall' : 1 < δ*(η/2)*κ*(n:ℝ) := by
      linarith only [hsmall,show (n:ℝ)*(η*δ*κ) = 2*(δ*(η/2)*κ*n) by ring]
    have ha := mul_lt_mul_of_pos_right hsmall' (sq_pos_of_pos hnP)
    have hb := (mul_le_mul_of_nonneg_left hcount₁ hδ.le).trans hmass
    apply (mul_lt_mul_iff_right₀ hpenPos).mp
    nlinarith only [ha,hb,
      show (δ*(η/2)*κ*(n:ℝ))*(n:ℝ)^2 = (κ*(n:ℝ)^3)*(δ*(η/2)) by ring,
      show δ*((B.card:ℝ)*(η/2)) = (B.card:ℝ)*(δ*(η/2)) by ring]
  obtain ⟨F,hF,hHit⟩ := hrem hNN χ c tag (1-η) (by simpa using hB)
  let w (e : Edge (Fin n)) : ℝ := if χ e ≠ c then 0 else if e∈F then 1 else y e + η
  have hnon (e : Edge (Fin n)) : 0 ≤ w e := by
    unfold w
    split
    · exact le_rfl
    split
    · norm_num
    exact add_nonneg (hy e).1 hη.le
  have hw : IsFractionalCover χ c w := by
    refine ⟨hnon,fun e he => if_pos he,?_⟩
    intro t ht
    by_cases hhit : ∃ e ∈ triangleEdges t, e ∈ F
    · obtain ⟨e,he,he'⟩ := hhit
      have h : w e = 1 := by simp [w,ht e (mem_triangleEdges.mp he),he']
      rw [← h]
      exact single_le_sum (fun f _ => hnon f) he
    · have hb : t ∉ B := fun hm => hhit (hHit t hm)
      have hr : 1-η ≤ ∑ e ∈ triangleEdges t, decoded Q (tag e) := by
        by_contra! h
        exact hb (mem_filter.mpr ⟨mem_univ _,ht,h⟩)
      have hu : 1-η ≤ ∑ e ∈ triangleEdges t, y e :=
        hr.trans (sum_rounded hQn y hy t).1
      obtain ⟨e,he⟩ := triangle_has_edge t
      have hη' : η ≤ ∑ _e ∈ triangleEdges t, η :=
        single_le_sum (fun _ _ => hη.le) (mem_triangleEdges.mpr he)
      have hW : (∑ e ∈ triangleEdges t,w e) =
          (∑ e ∈ triangleEdges t,y e) + ∑ _e ∈ triangleEdges t,η := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro e he
        simp [w,ht e (mem_triangleEdges.mp he),show e ∉ F from fun h => hhit ⟨e,he,h⟩]
      linarith only [hu,hη',hW]
  have hcost : coverMass w ≤ coverMass y+
      (Fintype.card (Edge (Fin n)):ℝ)*η+(F.card:ℝ) := by
    calc
      coverMass w ≤ ∑ e : Edge (Fin n), (y e+η+(if e ∈ F then 1 else 0)) := by
        apply sum_le_sum
        intro e _
        by_cases hχ : χ e = c <;> by_cases hf : e∈F <;>
          simp [w,hχ,hf] <;> linarith only [(hy e).1,hη.le]
      _ = _ := by simp [sum_add_distrib,coverMass,nsmul_eq_mul]
  have hedges : ((Fintype.card (Edge (Fin n)):ℝ)) ≤ (n:ℝ)^2 := by
    have H := edge_count_le (V := Fin n)
    simp only [Fintype.card_fin] at H
    exact_mod_cast H
  have H : (F.card:ℝ) ≤ η*(n:ℝ)^2 := by simpa using hF
  exact ⟨w,hw,by linarith only [hcost,H,mul_le_mul_of_nonneg_right hedges hη.le,
    show ε*(n:ℝ)^2 = 2*((n:ℝ)^2*η) by dsimp [η]; ring]⟩

end Jacobson.Rounding

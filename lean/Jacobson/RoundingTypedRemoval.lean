import Jacobson.FiniteEmbedding
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-! Triangle removal with finitely many edge labels. A copy of the vertex
set in each of three roles turns each allowed label pattern into an
ordinary triangle removal problem on the same original coloring. -/
namespace Jacobson.Rounding

open Finset SimpleGraph FiniteEmbedding
variable {V : Type} [Fintype V] [DecidableEq V] {K : ℕ}

abbrev Pattern (K : ℕ) := Edge (Fin 3) → Fin K

omit [Fintype V] in
def typedGraph (χ : Coloring V) (c : Color) (tag : Edge V → Fin K)
    (b : Pattern K) : SimpleGraph (V × Fin 3) where
  Adj x y := ∃ h : x.1 ≠ y.1, ∃ d : x.2 ≠ y.2,
    χ (pair x.1 y.1 h) = c ∧ tag (pair x.1 y.1 h) = b (pair x.2 y.2 d)
  symm := ⟨by
    rintro x y ⟨h,d,hc,ht⟩
    exact ⟨h.symm,d.symm,by simpa only [← pair_symm h] using hc,
      by simpa only [← pair_symm h,← pair_symm d] using ht⟩⟩
  loopless := ⟨by rintro x ⟨h,_,_,_⟩; exact h rfl⟩

omit [Fintype V] in
private noncomputable def erase (base : Edge V) (e : Sym2 (V × Fin 3)) : Edge V :=
  let vertices := (Sym2.map Prod.fst e).toFinset
  if h : vertices.card = 2 then ⟨vertices,h⟩ else base

omit [Fintype V] in
private theorem erase_pair (base : Edge V) (x y : V × Fin 3) (h : x.1 ≠ y.1) :
    erase base s(x,y) = pair x.1 y.1 h := by
  have hc := (pair x.1 y.1 h).property
  change ({x.1,y.1} : Finset V).card = 2 at hc
  simp [erase,Sym2.toFinset_mk_eq,hc,pair]

omit [Fintype V] in
private theorem typed_projection
    (χ : Coloring V) (c : Color) (tag : Edge V → Fin K) (b : Pattern K)
    (B : Finset (Triangle V))
    (hB : ∀ x y z : V × Fin 3,
      ∀ (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1),
        (typedGraph χ c tag b).Adj x y → (typedGraph χ c tag b).Adj x z →
        (typedGraph χ c tag b).Adj y z → triple hxy hxz hyz ∈ B)
    (S : Finset (V × Fin 3)) (hS : (typedGraph χ c tag b).IsNClique 3 S) :
    ∃ t ∈ B, S ⊆ t.val ×ˢ (univ : Finset (Fin 3)) := by
  classical
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := is3Clique_iff.mp hS
  let t := triple hxy.choose hxz.choose hyz.choose
  refine ⟨t,hB _ _ _ _ _ _ hxy hxz hyz,?_⟩
  intro a ha
  rcases mem_insert.mp ha with rfl|ha
  · simp [t,triple]
  rcases mem_insert.mp ha with rfl|ha
  · simp [t,triple]
  · obtain rfl := mem_singleton.mp ha
    simp [t,triple]

private theorem pattern_count
    (χ : Coloring V) (c : Color) (tag : Edge V → Fin K) (b : Pattern K)
    (B : Finset (Triangle V))
    (hB : ∀ x y z : V × Fin 3,
      ∀ (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1),
        (typedGraph χ c tag b).Adj x y → (typedGraph χ c tag b).Adj x z →
        (typedGraph χ c tag b).Adj y z → triple hxy hxz hyz ∈ B) :
    letI : DecidableRel (typedGraph χ c tag b).Adj := Classical.decRel _
    ((typedGraph χ c tag b).cliqueFinset 3).card ≤ 512 * B.card := by
  classical
  let S := (typedGraph χ c tag b).cliqueFinset 3
  let P (t : B) : Finset (Finset (V × Fin 3)) := (t.val.val ×ˢ (univ : Finset (Fin 3))).powerset
  have h (s : S) : ∃ t : B, s.val ∈ P t := by
    obtain ⟨t,ht,hsub⟩ := typed_projection χ c tag b B hB s.val (mem_cliqueFinset_iff.mp s.property)
    exact ⟨⟨t,ht⟩,mem_powerset.mpr hsub⟩
  choose f hf using h
  let g (s : S) : (t : B) × P t := ⟨f s,⟨s.val,hf s⟩⟩
  have hinj : Function.Injective g := by
    intro s t h
    exact Subtype.ext (congrArg (fun z : (a : B) × P a => z.2.val) h)
  have hcard := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_coe, Fintype.card_sigma] at hcard
  have fiber (t : B) : Fintype.card (P t) = 512 := by
    simp only [P,Fintype.card_coe,card_powerset,card_product,t.val.property,card_univ,Fintype.card_fin]
    decide
  simp only [fiber,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at hcard
  exact hcard.trans_eq (Nat.mul_comm _ _)

private theorem remove_pattern
    (χ : Coloring V) (c : Color) (tag : Edge V → Fin K) (b : Pattern K)
    (B : Finset (Triangle V))
    (hB : ∀ x y z : V × Fin 3,
      ∀ (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1),
        (typedGraph χ c tag b).Adj x y → (typedGraph χ c tag b).Adj x z →
        (typedGraph χ c tag b).Adj y z → triple hxy hxz hyz ∈ B)
    {ε : ℝ}
    (hs : 512*(B.card:ℝ) < SimpleGraph.triangleRemovalBound ε * (Fintype.card V*3:ℝ)^3) :
    ∃ F : Finset (Edge V), (F.card:ℝ) ≤ ε * (Fintype.card V*3:ℝ)^2 ∧
      ∀ x y z : V × Fin 3,
      ∀ (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1),
        (typedGraph χ c tag b).Adj x y → (typedGraph χ c tag b).Adj x z →
        (typedGraph χ c tag b).Adj y z →
        pair x.1 y.1 hxy ∈ F ∨ pair x.1 z.1 hxz ∈ F ∨ pair y.1 z.1 hyz ∈ F := by
  classical
  let G := typedGraph χ c tag b
  let _ : DecidableRel G.Adj := Classical.decRel _
  have hG : (((G.cliqueFinset 3).card:ℕ):ℝ) <
      SimpleGraph.triangleRemovalBound ε * (Fintype.card (V × Fin 3):ℝ)^3 := by
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    have H : ((G.cliqueFinset 3).card : ℝ) ≤ 512*(B.card:ℝ) := by
      exact_mod_cast pattern_count χ c tag b B hB
    exact H.trans_lt hs
  obtain ⟨G',hsub,hd,hsmall,hfree⟩ := SimpleGraph.triangle_removal hG
  let _ : DecidableRel G'.Adj := hd
  let gone := G.edgeFinset \ G'.edgeFinset
  have hg : (gone.card:ℝ) ≤ ε * (Fintype.card V*3:ℝ)^2 := by
    rw [show gone = G.edgeFinset \ G'.edgeFinset from rfl,cast_card_sdiff (edgeFinset_mono hsub)]
    simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using hsmall.le
  by_cases hv : Nonempty (Edge V)
  · let base := Classical.choice hv
    let F := gone.image (erase base)
    have hF : (F.card:ℝ) ≤ gone.card := by exact_mod_cast card_image_le
    refine ⟨F,hF.trans hg,?_⟩
    intro x y z hxy hxz hyz a b d
    have edge {u v : V × Fin 3} (huv : u.1 ≠ v.1) (hadj : G.Adj u v)
        (hng : pair u.1 v.1 huv ∉ F) : G'.Adj u v := by
      by_contra hh
      have hs : s(u,v) ∈ gone := mem_sdiff.mpr
        ⟨mem_edgeFinset.mpr ((G.mem_edgeSet).mpr hadj),
          fun H => hh ((G'.mem_edgeSet).mp (mem_edgeFinset.mp H))⟩
      exact hng (mem_image.mpr ⟨s(u,v),hs,erase_pair _ _ _ huv⟩)
    by_contra! no
    have H : G'.IsNClique 3 {x,y,z} := is3Clique_iff.mpr
      ⟨x,y,z,edge hxy a no.1,edge hxz b no.2.1,edge hyz d no.2.2,rfl⟩
    exact H.not_cliqueFree hfree
  · refine ⟨∅,by simpa using (Nat.cast_nonneg gone.card).trans hg,?_⟩
    intro x y _ hxy _ _ _ _ _
    exact (hv ⟨pair x.1 y.1 hxy⟩).elim

set_option maxHeartbeats 1500000 in
/-- A uniform few-pattern removal theorem. The cardinality threshold
depends only on the number of edge labels and the edge-deletion budget. -/
theorem typed_triangle_removal (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {V : Type} [Fintype V] [DecidableEq V],
      0 < Fintype.card V → ∀ (χ : Coloring V) (c : Color)
      (tag : Edge V → Fin K) (bad : Pattern K → Prop) (B : Finset (Triangle V)),
      (B.card:ℝ) < κ * (Fintype.card V:ℝ)^3 →
      (∀ b, bad b → ∀ x y z : V × Fin 3,
        ∀ (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1),
          (typedGraph χ c tag b).Adj x y → (typedGraph χ c tag b).Adj x z →
          (typedGraph χ c tag b).Adj y z → triple hxy hxz hyz ∈ B) →
      ∃ F : Finset (Edge V), (F.card:ℝ) ≤ ε * (Fintype.card V:ℝ)^2 ∧
        ∀ b, bad b → ∀ x y z : V × Fin 3,
        ∀ (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1),
          (typedGraph χ c tag b).Adj x y → (typedGraph χ c tag b).Adj x z →
          (typedGraph χ c tag b).Adj y z →
          pair x.1 y.1 hxy ∈ F ∨ pair x.1 z.1 hxz ∈ F ∨ pair y.1 z.1 hyz ∈ F := by
  classical
  let M := (Fintype.card (Pattern K):ℝ)
  let a := ε / (9*(M+1))
  have hM : 0 ≤ M := by positivity
  have hA : 0 < a := div_pos hε (by linarith)
  let κ := SimpleGraph.triangleRemovalBound a / 512
  have hk : 0 < κ := div_pos (triangleRemovalBound_pos hA) (by norm_num)
  refine ⟨κ,hk,?_⟩
  intro V _ _ hV χ c tag bad B hs hb
  have hV' : 0 < (Fintype.card V:ℝ) := by exact_mod_cast hV
  have H : 512*(B.card:ℝ) <
      SimpleGraph.triangleRemovalBound a * (Fintype.card V*3:ℝ)^3 := calc
    _ < 512*(κ * (Fintype.card V:ℝ)^3) := mul_lt_mul_of_pos_left hs (by norm_num)
    _ = SimpleGraph.triangleRemovalBound a * (Fintype.card V:ℝ)^3 := by dsimp [κ]; ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV'.le (by linarith) 3)
        (triangleRemovalBound_pos hA).le
  have hF (b : Pattern K) : ∃ F : Finset (Edge V),
      (F.card:ℝ) ≤ a * (Fintype.card V*3:ℝ)^2 ∧
      (bad b → ∀ x y z : V × Fin 3,
        ∀ (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1),
          (typedGraph χ c tag b).Adj x y → (typedGraph χ c tag b).Adj x z →
          (typedGraph χ c tag b).Adj y z →
          pair x.1 y.1 hxy ∈ F ∨ pair x.1 z.1 hxz ∈ F ∨ pair y.1 z.1 hyz ∈ F) := by
    by_cases h : bad b
    · obtain ⟨F,hF,hF'⟩ := remove_pattern χ c tag b B (hb b h) H
      exact ⟨F,hF,fun _ => hF'⟩
    · exact ⟨∅,by simp; positivity,fun h' => (h h').elim⟩
  choose F hsize hhit using hF
  refine ⟨univ.biUnion F,?_,?_⟩
  · calc
      _ ≤ ∑ b, ((F b).card:ℝ) := by exact_mod_cast (card_biUnion_le (s := univ) (t := F))
      _ ≤ ∑ _b : Pattern K, a*(Fintype.card V*3:ℝ)^2 := sum_le_sum fun b _ => hsize b
      _ = M*(a*(Fintype.card V*3:ℝ)^2) := by simp [M,nsmul_eq_mul]
      _ ≤ _ := by
        have ha : (9*(M+1))*a = ε := by dsimp [a]; field_simp
        have hab : M*(a*9) ≤ ε := by nlinarith only [ha,hA.le]
        have h := mul_le_mul_of_nonneg_right hab (sq_nonneg (Fintype.card V:ℝ))
        have eq : M * (a * (Fintype.card V * 3 : ℝ)^2) =
            M * (a*9) * (Fintype.card V:ℝ)^2 := by ring
        rw [eq]
        exact h
  · intro b hb x y z hxy hxz hyz ha hb' hc
    have lift_mem {e : Edge V} (he : e ∈ F b) : e ∈ univ.biUnion F :=
      mem_biUnion.mpr ⟨b,mem_univ _,he⟩
    rcases hhit b hb x y z hxy hxz hyz ha hb' hc with h|h|h
    · exact Or.inl (lift_mem h)
    · exact Or.inr (Or.inl (lift_mem h))
    · exact Or.inr (Or.inr (lift_mem h))

end Jacobson.Rounding

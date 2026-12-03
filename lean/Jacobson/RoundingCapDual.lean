import Jacobson.FiniteEmbedding

/-! Adding one capacity row per permitted triangle gives a bounded-weight
primal and a dual with an edge cost and a separate triangle penalty. -/
namespace Jacobson.Rounding

open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev Mono (χ : Coloring V) (c : Color) :=
  {t : Triangle V // Monochromatic χ c t}

private noncomputable def expand {χ : Coloring V} {c : Color} (x : Mono χ c → ℝ) (t : Triangle V) :=
  if h : Monochromatic χ c t then x ⟨t,h⟩ else 0

private theorem sum_expand {χ : Coloring V} {c : Color} (x : Mono χ c → ℝ) (f : Triangle V → ℝ) :
    (∑ t, f t * expand x t) = ∑ t : Mono χ c, f t.val * x t := by
  classical
  calc
    (∑ t, f t * expand x t) = ∑ t ∈ univ.filter (Monochromatic χ c), f t * expand x t := by
      rw [sum_filter]
      exact sum_congr rfl (fun t _ => by by_cases h : Monochromatic χ c t <;> simp [expand,h])
    _ = _ := sum_bij (fun t ht => ⟨t, (mem_filter.mp ht).2⟩)
      (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun t _ => ⟨t.val, mem_filter.mpr ⟨mem_univ _,t.property⟩, Subtype.ext rfl⟩)
      (fun t ht => by simp [expand,(mem_filter.mp ht).2])

private noncomputable def rows {χ : Coloring V} {c : Color} (δ : ℝ) :
    Edge V ⊕ Mono χ c → Mono χ c → ℝ
  | .inl e, t => if Incident e t.val then 1 else 0
  | .inr i, t => if i=t then δ⁻¹ else 0

set_option maxHeartbeats 1000000 in
/-- An attained capped fractional packing and nonnegative soft-cover costs.
The penalty pays each triangle's uncovered amount at rate δ. -/
theorem cappedPacking_dual (χ : Coloring V) (c : Color) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ x : Triangle V → ℝ, ∃ y : Edge V → ℝ, ∃ z : Triangle V → ℝ,
      IsFractionalPacking χ c x ∧ (∀ t, x t ≤ δ) ∧
      (∀ e, y e ∈ Set.Icc (0:ℝ) 1) ∧ (∀ e, χ e ≠ c → y e = 0) ∧
      (∀ t, 0 ≤ z t) ∧ (∀ t, Monochromatic χ c t → 1 ≤ (∑ e ∈ triangleEdges t, y e) + z t) ∧
      coverMass y + δ * (∑ t, z t) ≤ packingMass x := by
  classical
  let A : Edge V ⊕ Mono χ c → Mono χ c → ℝ := rows δ
  obtain ⟨p,hp,hmax⟩ := LinearPacking.exists_primal_maximum A
    (by intro i j; cases i <;> simp only [A,rows] <;> split <;> positivity)
    (by
      intro j
      refine ⟨.inr j,?_⟩
      simpa [A,rows] using (one_le_inv₀ hδ).mpr hδ₁)
  obtain ⟨d,hd,hdcost⟩ := LinearPacking.exists_dual_of_upper_bound A
    (LinearPacking.total p) hmax
  let y (e : Edge V) := if χ e = c then min (d (.inl e)) 1 else 0
  let z (t : Mono χ c) := δ⁻¹ * d (.inr t)
  let x := expand p
  have hx : IsFractionalPacking χ c x := by
    refine ⟨fun t => ?_, fun t ht => ?_, fun e => ?_⟩
    · by_cases h : Monochromatic χ c t <;> simp [x,expand,h,hp.1]
    · by_contra h
      simp [x,expand,h] at ht
    · calc
        (∑ t ∈ edgeTriangles e, x t) =
            ∑ t : Triangle V, (if Incident e t then 1 else 0) * x t := by
          simp [sum_filter,ite_mul,edgeTriangles]
        _ = LinearPacking.load A p (.inl e) := sum_expand p _
        _ ≤ 1 := hp.2 _
  have xCap (t : Triangle V) : x t ≤ δ := by
    by_cases h : Monochromatic χ c t
    · let i : Mono χ c := ⟨t,h⟩
      have hl := hp.2 (.inr i)
      simp only [LinearPacking.load,A,rows,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true] at hl
      have hl' : p i ≤ δ := by
        rw [inv_mul_eq_div] at hl
        exact (div_le_iff₀ hδ).mp hl |>.trans_eq (one_mul δ)
      simpa [x,expand,h] using hl'
    · simpa [x,expand,h] using hδ.le
  have hy₀ (e : Edge V) : 0 ≤ y e := by
    by_cases he : χ e = c <;> simp [y,he,hd.1 (.inl e),zero_le_one]
  have hy₁ (e : Edge V) : y e ≤ 1 := by
    by_cases he : χ e = c <;> simp [y,he]
  have hz (t : Triangle V) : 0 ≤ expand z t := by
    by_cases ht : Monochromatic χ c t
    · simpa only [expand,ht,dif_pos,z] using mul_nonneg (inv_nonneg.mpr hδ.le) (hd.1 (.inr ⟨t,ht⟩))
    · simp [expand,ht]
  have hc (t : Triangle V) (ht : Monochromatic χ c t) :
      1 ≤ (∑ e ∈ triangleEdges t, y e) + expand z t := by
    by_cases h : ∃ e ∈ triangleEdges t, 1 ≤ d (.inl e)
    · obtain ⟨e,he,hd'⟩ := h
      have he' : y e = 1 := by simp [y,ht e (mem_triangleEdges.mp he),min_eq_right hd']
      have hs := single_le_sum (fun f (_ : f ∈ triangleEdges t) => hy₀ f) he
      linarith only [hz t,hs,he']
    · push Not at h
      have he (e : Edge V) (he : e ∈ triangleEdges t) : y e = d (.inl e) := by
        simp [y,ht e (mem_triangleEdges.mp he),min_eq_left (h e he).le]
      have ht' := hd.2 ⟨t,ht⟩
      rw [Fintype.sum_sum_type] at ht'
      simp only [A,rows,ite_mul,zero_mul,one_mul,sum_ite_eq',mem_univ,if_true,
        ← sum_filter] at ht'
      simp only [expand,ht,dif_pos,z]
      rw [sum_congr rfl he]
      exact ht'
  refine ⟨x,y,expand z,hx,xCap,fun e => ⟨hy₀ e,hy₁ e⟩,fun e he => if_neg he,hz,hc,?_⟩
  rw [show packingMass x = LinearPacking.total p by
    simpa only [packingMass,LinearPacking.total,one_mul] using sum_expand p (fun _ => 1)]
  rw [LinearPacking.total,Fintype.sum_sum_type] at hdcost
  have hY : coverMass y ≤ ∑ e, d (.inl e) := by
    apply sum_le_sum
    intro e _
    dsimp only [y]
    split
    · exact min_le_left _ _
    · exact hd.1 _
  have hZ : δ * (∑ t, expand z t) = ∑ t : Mono χ c, d (.inr t) := by
    rw [show (∑ t, expand z t) = ∑ t, z t by simpa only [one_mul] using sum_expand z (fun _ => 1)]
    simp [z,mul_sum,hδ.ne']
  rw [hZ]
  exact (add_le_add hY (le_refl (∑ t : Mono χ c, d (.inr t)))).trans hdcost

end Jacobson.Rounding

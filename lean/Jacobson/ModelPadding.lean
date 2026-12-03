import Jacobson.FiniteEmbedding

/-! Simultaneous color padding on a single finite probability model, including
the capacity inequality obtained from a random ordered triple. -/

namespace Jacobson.FiniteModel

open FlagSampling
variable {V : Type*} [Fintype V]

def other : Color → Color | .red => .blue | .blue => .red

noncomputable def indicator (M : FiniteModel V) (c : Color) (x y : V) : ℝ :=
  if M.color x y = c then 1 else 0

noncomputable def meanEdge (M : FiniteModel V) (f : V → V → ℝ) : ℝ :=
  expect M.vertexMass (fun x => expect M.vertexMass (f x))

noncomputable def colorMass (M : FiniteModel V) (c : Color) : ℝ := M.meanEdge (M.indicator c)

private theorem const_mean (M : FiniteModel V) (a : ℝ) :
    expect M.vertexMass (fun _ => a) = a := by
  simp [expect, ← Finset.sum_mul, M.vertexMass_total]

private theorem mean_add (M : FiniteModel V) (f g : V → ℝ) :
    expect M.vertexMass (fun x => f x + g x) = expect M.vertexMass f + expect M.vertexMass g := by
  simp [expect, mul_add, Finset.sum_add_distrib]

private theorem meanEdge_linear (M : FiniteModel V) (f g : V → V → ℝ) (a b : ℝ) :
    M.meanEdge (fun x y => a * f x y + b * g x y) = a * M.meanEdge f + b * M.meanEdge g := by
  unfold meanEdge
  simp_rw [expect_linear]

theorem colorMass_lower (M : FiniteModel V) (c : Color) :
    1/3 ≤ M.colorMass c + M.fee (other c) := by
  let F (x y : V) := M.indicator c x y + M.colorWeight (other c) x y
  have hnon (x y : V) : 0 ≤ F x y := add_nonneg
    (by dsimp [indicator]; split <;> norm_num) (M.colorWeight_nonneg _ x y)
  have hpoint (x y z : V) : 1 ≤ F x y + F x z + F y z := by
    have hone (a b : V) (h : M.color a b = c) : 1 ≤ F a b := by
      dsimp [F,indicator]
      rw [if_pos h]
      linarith [M.colorWeight_nonneg (other c) a b]
    by_cases hx : M.color x y = c
    · linarith [hone _ _ hx, hnon x z, hnon y z]
    by_cases hy : M.color x z = c
    · linarith [hone _ _ hy, hnon x y, hnon y z]
    by_cases hz : M.color y z = c
    · linarith [hone _ _ hz, hnon x z, hnon x y]
    have hc (a : Color) (hn : a ≠ c) : a = other c := by cases a <;> cases c <;> simp_all [other]
    have ha := hc _ hx
    have hb := hc _ hy
    have hd := hc _ hz
    simpa only [F,indicator,colorWeight,if_neg hx,if_neg hy,if_neg hz,if_pos ha,if_pos hb,
      if_pos hd,zero_add] using M.covers x y z (ha.trans hb.symm) (ha.trans hd.symm)
  have hmean (x y : V) := expect_mono M.vertexMass_nonneg (fun z => hpoint x y z)
  simp_rw [const_mean, mean_add, const_mean] at hmean
  have hmean₂ (x : V) := expect_mono M.vertexMass_nonneg (fun y => hmean x y)
  simp_rw [const_mean, mean_add, const_mean] at hmean₂
  have hmean₃ := expect_mono M.vertexMass_nonneg hmean₂
  simp_rw [const_mean, mean_add, const_mean] at hmean₃
  have hf : M.meanEdge F = M.colorMass c + M.fee (other c) := by
    unfold meanEdge colorMass fee rowFee
    simp only [F, mean_add, meanEdge]
  change 1 ≤ M.meanEdge F + M.meanEdge F + M.meanEdge F at hmean₃
  rw [hf] at hmean₃
  linarith

private theorem affine_range {s w : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hw : w ≤ 1) :
    w ≤ (1-s)*w+s ∧ (1-s)*w+s ≤ 1 := by
  constructor <;> nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hw),
    mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hw)]

/-- One affine padding parameter for each color, both applied to one model. -/
noncomputable def pad (M : FiniteModel V) (s : Color → ℝ) (hs : ∀ c, s c ∈ Set.Icc (0:ℝ) 1) :
    FiniteModel V where
  vertexMass := M.vertexMass
  vertexMass_nonneg := M.vertexMass_nonneg
  vertexMass_total := M.vertexMass_total
  color := M.color
  color_symm := M.color_symm
  weight x y := (1-s (M.color x y))*M.weight x y + s (M.color x y)
  weight_symm x y := by rw [M.color_symm x y, M.weight_symm x y]
  weight_nonneg x y := (M.weight_nonneg x y).trans (affine_range (hs _) (M.weight_le_one x y)).1
  weight_le_one x y := (affine_range (hs _) (M.weight_le_one x y)).2
  covers x y z h₁ h₂ := (M.covers _ _ _ h₁ h₂).trans (add_le_add (add_le_add
    (affine_range (hs _) (M.weight_le_one x y)).1 (affine_range (hs _) (M.weight_le_one x z)).1)
    (affine_range (hs _) (M.weight_le_one y z)).1)

theorem pad_fee (M : FiniteModel V) (s : Color → ℝ) (hs : ∀ c, s c ∈ Set.Icc (0:ℝ) 1) (c : Color) :
    (M.pad s hs).fee c = (1-s c)*M.fee c + s c*M.colorMass c := by
  have hp (x y : V) : (M.pad s hs).colorWeight c x y =
      (1-s c)*M.colorWeight c x y + s c*M.indicator c x y := by
    by_cases h : M.color x y = c <;> simp [colorWeight, pad, indicator, h]
  change M.meanEdge ((M.pad s hs).colorWeight c) = _
  rw [show (M.pad s hs).colorWeight c = _ from funext fun x => funext (hp x)]
  exact meanEdge_linear ..

theorem exists_joint_padding (M : FiniteModel V) {a : ℝ}
    (lo : ∀ c, M.fee c ≤ a) (hi : a ≤ 1/6) :
    ∃ s : Color → ℝ, ∃ hs : ∀ c, s c ∈ Set.Icc (0:ℝ) 1, ∀ c, (M.pad s hs).fee c = a := by
  have hcapacity (c : Color) : a ≤ M.colorMass c := by
    linarith only [M.colorMass_lower c, lo (other c), hi]
  have hchoose (c : Color) : ∃ s ∈ Set.Icc (0:ℝ) 1, (1-s)*M.fee c + s*M.colorMass c = a := by
    rcases (lo c).eq_or_lt with h|h
    · exact ⟨0, ⟨le_rfl,zero_le_one⟩, by simpa using h⟩
    have hd := sub_pos.mpr (h.trans_le (hcapacity c))
    let s := (a - M.fee c)/(M.colorMass c - M.fee c)
    have he : s*(M.colorMass c - M.fee c) = a - M.fee c := div_mul_cancel₀ _ hd.ne'
    refine ⟨s, ⟨div_nonneg (sub_nonneg.mpr h.le) hd.le, ?_⟩, by nlinarith only [he]⟩
    exact (div_le_one hd).mpr (sub_le_sub_right (hcapacity c) _)
  choose s hs he using hchoose
  exact ⟨s,hs,fun c => (M.pad_fee s hs c).trans (he c)⟩

theorem equal_tenth_model_of_counterexample (h : ¬ CoverJacobsonLowerBound) :
    ∃ n : ℕ, ∃ M : FiniteModel (Fin n), ∀ c, M.fee c = 1/10 := by
  obtain ⟨n, M, hr, hb⟩ := FiniteEmbedding.cheap_model_of_not_cover_lower h
  have hl (c : Color) : M.fee c ≤ 1/10 := by cases c <;> first | exact hr.le | exact hb.le
  obtain ⟨s, hs, he⟩ := M.exists_joint_padding hl (by norm_num)
  exact ⟨n,M.pad s hs,he⟩

end Jacobson.FiniteModel

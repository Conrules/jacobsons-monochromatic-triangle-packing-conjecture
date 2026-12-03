import Jacobson.MomentLimit

/-! Variation of the actual vertex probabilities in a finite feasible model.
The least-norm convex combination of the two centered weighted degree
functions provides one simultaneous descent direction for both fees. -/

namespace Jacobson.FiniteStationarity

open Finset FlagSampling FiniteModel
variable {V : Type} [Fintype V] (M : FiniteModel V)

private noncomputable abbrev E (f : V → ℝ) := FlagSampling.expect M.vertexMass f

private theorem Econst (a : ℝ) : E M (fun _ => a) = a := by
  simp [E, FlagSampling.expect, ← sum_mul, M.vertexMass_total]

private theorem Eadd (f g : V → ℝ) :
    E M (fun x => f x + g x) = E M f + E M g := by
  simp [E, FlagSampling.expect, mul_add, sum_add_distrib]

private theorem Esmul (a : ℝ) (f : V → ℝ) :
    E M (fun x => a * f x) = a * E M f := by
  unfold E FlagSampling.expect
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by ring

private theorem Eflip (f : V → V → ℝ) :
    E M (fun x => E M (f x)) = E M (fun y => E M (fun x => f x y)) := by
  unfold E FlagSampling.expect
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

private theorem weight_box (c : Color) (x y : V) : M.colorWeight c x y ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨M.colorWeight_nonneg _ _ _,?_⟩
  unfold colorWeight
  split
  · exact M.weight_le_one _ _
  · exact zero_le_one

private theorem row_box (c : Color) (x : V) : M.rowFee c x ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨expect_nonneg M.vertexMass_nonneg (M.colorWeight_nonneg c x),
    (expect_mono M.vertexMass_nonneg (fun y => (weight_box M c x y).2)).trans (Econst M 1).le⟩

noncomputable def centered (c : Color) (x : V) : ℝ := M.rowFee c x - M.fee c

private theorem mean_centered (c : Color) : E M (centered M c) = 0 := by
  change E M (fun x => M.rowFee c x - M.fee c) = 0
  simp only [sub_eq_add_neg, Eadd, Econst]
  change M.fee c + -M.fee c = 0
  ring

private theorem centered_box (c : Color) (x : V) : |centered M c x| ≤ 1 := by
  rw [abs_le]
  have h := row_box M c x
  have h₀ := M.fee_nonneg c
  have h₁ := M.fee_le_one c
  unfold centered
  constructor <;> linarith [h.1,h.2]

noncomputable def blend (q : ℝ) (x : V) : ℝ :=
  q * centered M .red x + (1-q) * centered M .blue x

private theorem mean_blend (q : ℝ) : E M (blend M q) = 0 := by
  change E M (fun x => q * centered M .red x + (1-q) * centered M .blue x) = 0
  rw [Eadd,Esmul,Esmul,mean_centered,mean_centered]
  ring

private theorem blend_box {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (x : V) :
    |blend M q x| ≤ 1 := by
  have ha := abs_add_le (q * centered M .red x) ((1-q) * centered M .blue x)
  rw [abs_mul, abs_mul,abs_of_nonneg hq.1,abs_of_nonneg (sub_nonneg.mpr hq.2)] at ha
  have h₁ := mul_le_mul_of_nonneg_left (centered_box M .red x) hq.1
  have h₂ := mul_le_mul_of_nonneg_left (centered_box M .blue x) (sub_nonneg.mpr hq.2)
  unfold blend
  linarith

private noncomputable def pairing (f g : V → ℝ) : ℝ := E M fun x => f x * g x

private theorem pair_symm (f g : V → ℝ) : pairing M f g = pairing M g f := by
  simp only [pairing,mul_comm]

private theorem pair_blend (q : ℝ) (f : V → ℝ) :
    pairing M (blend M q) f =
    q * pairing M (centered M .red) f + (1-q) * pairing M (centered M .blue) f := by
  unfold pairing blend
  simpa only [add_mul, mul_assoc] using
    expect_linear M.vertexMass (fun x => centered M .red x * f x)
      (fun x => centered M .blue x * f x) q (1-q)

noncomputable def rowVariance (q : ℝ) := pairing M (blend M q) (blend M q)

private theorem exists_price : ∃ q ∈ Set.Icc (0:ℝ) 1, ∀ c : Color,
    rowVariance M q ≤ pairing M (blend M q) (centered M c) := by
  let A := pairing M (centered M .red) (centered M .red)
  let B := pairing M (centered M .blue) (centered M .blue)
  let C := pairing M (centered M .red) (centered M .blue)
  have er (q : ℝ) : pairing M (blend M q) (centered M .red) = q*A+(1-q)*C := by
    rw [pair_blend, pair_symm M (centered M .blue) (centered M .red)]
  have eb (q : ℝ) : pairing M (blend M q) (centered M .blue) = q*C+(1-q)*B :=
    pair_blend ..
  have ev (q : ℝ) : rowVariance M q = q*(q*A+(1-q)*C) + (1-q)*(q*C+(1-q)*B) := by
    unfold rowVariance
    rw [pair_blend, pair_symm M (centered M .red), pair_symm M (centered M .blue),er,eb]
  by_cases hA : A ≤ C
  · refine ⟨1,⟨zero_le_one, le_rfl⟩,?_⟩
    intro c
    cases c <;> simp [ev,er,eb,hA]
  by_cases hB : B ≤ C
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
    intro c
    cases c <;> simp [ev,er,eb,hB]
  let q := (B-C)/(A+B-2*C)
  have hd : 0 < A+B-2*C := by linarith
  have hq : q ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith) hd.le,
    (div_le_iff₀ hd).mpr (by linarith)⟩
  have hmul : q*(A+B-2*C) = B-C := div_mul_cancel₀ _ hd.ne'
  have he : q*A+(1-q)*C = q*C+(1-q)*B := by linarith only [hmul]
  refine ⟨q,hq,?_⟩
  intro c
  cases c <;> simp only [ev,er,eb,he] <;> nlinarith

private theorem var_box {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) :
    rowVariance M q ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨expect_nonneg M.vertexMass_nonneg (fun x => mul_self_nonneg _),
    (expect_mono M.vertexMass_nonneg (f := fun x => blend M q x * blend M q x)
      (g := fun _ => (1:ℝ)) (fun x => ?_)).trans (Econst M 1).le⟩
  have h := abs_le.mp (blend_box M hq x)
  nlinarith only [mul_nonneg (by linarith only [h.2] : 0 ≤ 1-blend M q x)
    (by linarith only [h.1] : 0 ≤ 1+blend M q x)]

private noncomputable def tilted (f : V → ℝ) (s : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hf : ∀ x, |f x| ≤ 1) (hm : E M f = 0) :
    FiniteModel V := { M with
  vertexMass := fun x => M.vertexMass x * (1 - s * f x)
  vertexMass_nonneg := fun x => mul_nonneg (M.vertexMass_nonneg x)
    (sub_nonneg.mpr (by
      have hx := mul_le_mul_of_nonneg_left (abs_le.mp (hf x)).2 hs.1
      linarith [hs.2]))
  vertexMass_total := by
    change E M (fun x => 1 - s*f x) = 1
    have H := expect_linear M.vertexMass (fun _ => (1:ℝ)) f 1 (-s)
    simpa only [one_mul,neg_mul,← sub_eq_add_neg,Econst M 1,hm,mul_zero,add_zero] using H }

private noncomputable def edgeMean (f : V → V → ℝ) := E M fun x => E M (f x)

private theorem edge_add (f g : V → V → ℝ) :
    edgeMean M (fun x y => f x y + g x y) = edgeMean M f + edgeMean M g := by
  unfold edgeMean
  simp_rw [Eadd]

private theorem edge_smul (a : ℝ) (f : V → V → ℝ) :
    edgeMean M (fun x y => a * f x y) = a * edgeMean M f := by
  unfold edgeMean
  simp_rw [Esmul]

private theorem tilt_expansion (c : Color) (f : V → ℝ) (s : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hf : ∀ x, |f x| ≤ 1) (hm : E M f = 0) :
    (tilted M f s hs hf hm).fee c =
      M.fee c - 2*s*pairing M f (centered M c) +
        s^2*edgeMean M (fun x y => f x * f y * M.colorWeight c x y) := by
  let w := M.colorWeight c
  have expand : (tilted M f s hs hf hm).fee c =
      edgeMean M (fun x y => w x y + (-s)*(f x * w x y) +
          (-s)*(f y * w x y) + s^2*(f x*f y*w x y)) := by
    unfold fee rowFee edgeMean E FlagSampling.expect
    apply sum_congr rfl
    intro x _
    change M.vertexMass x*(1-s*f x) *
      (∑ y, M.vertexMass y*(1-s*f y)*w x y) = _
    simp_rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring
  have first : edgeMean M (fun x y => f x * w x y) =
      pairing M f (M.rowFee c) := by
    unfold edgeMean pairing
    simp_rw [Esmul]
    rfl
  have second : edgeMean M (fun x y => f y * w x y) =
      pairing M f (M.rowFee c) := by
    unfold edgeMean
    rw [Eflip]
    calc
      _ = E M (fun y => E M (fun x => f y * w y x)) := by
        apply congrArg (E M)
        funext y
        apply congrArg (E M)
        funext x
        rw [show w x y = w y x from M.colorWeight_symm c x y]
      _ = _ := first
  have center : pairing M f (M.rowFee c) = pairing M f (centered M c) := by
    have hx (x : V) : f x * centered M c x = f x * M.rowFee c x + (-M.fee c) * f x := by
      unfold centered
      ring
    unfold pairing
    simp_rw [hx]
    rw [Eadd,Esmul,hm]
    ring
  rw [expand,edge_add,edge_add,edge_add,edge_smul,edge_smul,edge_smul,first,second,center]
  change M.fee c + _ + _ + _ = _
  ring

private theorem tilt_bound (c : Color) (f : V → ℝ) (s : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hf : ∀ x, |f x| ≤ 1) (hm : E M f = 0) :
    (tilted M f s hs hf hm).fee c ≤
      M.fee c - 2*s*pairing M f (centered M c) + s^2 := by
  rw [tilt_expansion]
  have he : edgeMean M (fun x y => f x * f y * M.colorWeight c x y) ≤ 1 := by
    apply (expect_mono M.vertexMass_nonneg (g := fun _ => (1:ℝ)) _).trans (Econst M 1).le
    intro x
    apply (expect_mono M.vertexMass_nonneg (g := fun _ => (1:ℝ)) _).trans (Econst M 1).le
    intro y
    have hab : |f x * f y| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (hf x) (hf y) (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hw := weight_box M c x y
    exact (mul_le_mul (le_abs_self _ |>.trans hab) hw.2 hw.1 zero_le_one).trans (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg s)]

/-- The same feasible change of vertex probabilities reduces each fee by
at least the square of the variance of a single price-weighted degree. -/
theorem simultaneous_descent : ∃ q ∈ Set.Icc (0:ℝ) 1, ∃ N : FiniteModel V,
    (∀ c, N.fee c ≤ M.fee c - (rowVariance M q)^2) ∧
    N.color = M.color ∧ N.weight = M.weight := by
  obtain ⟨q,hq,h⟩ := exists_price M
  let s := rowVariance M q
  have hs := var_box M hq
  let N := tilted M (blend M q) s hs (blend_box M hq) (mean_blend M q)
  refine ⟨q,hq,N,?_,rfl,rfl⟩
  intro c
  have hb := tilt_bound M c (blend M q) s hs (blend_box M hq) (mean_blend M q)
  have hc := mul_le_mul_of_nonneg_left (h c) hs.1
  change N.fee c ≤ M.fee c - s^2
  change N.fee c ≤ M.fee c - 2*s*_ + s^2 at hb
  change s*s ≤ s*_ at hc
  nlinarith only [hb,hc]

/-- Unconditional quantitative stationarity relative to any global lower
bound on jointly attainable finite-model fees. -/
theorem approximate_stationarity {t : ℝ}
    (ht : ∀ v ∈ FiniteModel.attainable, t ≤ max v.1 v.2) :
    ∃ q ∈ Set.Icc (0:ℝ) 1, 0 ≤ rowVariance M q ∧
      (rowVariance M q)^2 ≤ max (M.fee .red) (M.fee .blue) - t := by
  obtain ⟨q,hq,N,hn,_,_⟩ := simultaneous_descent M
  have hN := ht N.bothFees ⟨V,inferInstance,N,rfl⟩
  change t ≤ max (N.fee .red) (N.fee .blue) at hN
  have hb := max_le (hn .red |>.trans (sub_le_sub_right (le_max_left _ (M.fee .blue)) _))
    (hn .blue |>.trans (sub_le_sub_right (le_max_right (M.fee .red) _) _))
  exact ⟨q,hq,(var_box M hq).1,by linarith⟩

end Jacobson.FiniteStationarity

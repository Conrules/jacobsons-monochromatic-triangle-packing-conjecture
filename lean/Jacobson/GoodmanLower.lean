import Jacobson.ExtremalValue

/-! An unconditional fractional benchmark. In a random triple, the average
number of bichromatic wedges is at most 3/2. The cover covers all the remaining
monochromatic triangles; this gives a lower bound on the balanced extremal fee. -/

namespace Jacobson.Goodman

open FiniteModel FlagSampling
variable {V : Type*} [Fintype V]

private theorem constE (M : FiniteModel V) (a : ℝ) : expect M.vertexMass (fun _ => a) = a := by
  simp [expect, ← Finset.sum_mul, M.vertexMass_total]

private theorem affineE (M : FiniteModel V) (a b : ℝ) (f : V → ℝ) :
    expect M.vertexMass (fun x => a + b*f x) = a + b*expect M.vertexMass f := by
  simpa [constE] using expect_linear M.vertexMass (fun _ => (1:ℝ)) f a b

private theorem addE (M : FiniteModel V) (f g : V → ℝ) :
    expect M.vertexMass (fun x => f x + g x) = expect M.vertexMass f + expect M.vertexMass g := by
  simp [expect,mul_add,Finset.sum_add_distrib]

private noncomputable def triple (M : FiniteModel V) (f : V → V → V → ℝ) : ℝ :=
  expect M.vertexMass fun x => expect M.vertexMass fun y => expect M.vertexMass fun z => f x y z

private theorem exchange (M : FiniteModel V) (f : V → V → ℝ) :
    expect M.vertexMass (fun x => expect M.vertexMass (f x)) =
    expect M.vertexMass (fun y => expect M.vertexMass (fun x => f x y)) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem rotate (M : FiniteModel V) (f : V → V → V → ℝ) :
    triple M (fun x y z => f z x y) = triple M f := by
  unfold triple
  rw [exchange M (fun x y => expect M.vertexMass fun z => f x y z)]
  congr 1
  funext x
  exact exchange M (fun y z => f z x y)

private theorem triple_add (M : FiniteModel V) (f g : V → V → V → ℝ) :
    triple M (fun x y z => f x y z + g x y z) = triple M f + triple M g := by
  unfold triple
  simp_rw [addE]

private noncomputable def rooted (M : FiniteModel V) (x y z : V) : ℝ :=
  let a := M.indicator .red x y
  let b := M.indicator .red x z
  M.weight x y + (a + (1-2*a)*b)/2

private theorem point_sum (M : FiniteModel V) (x y z : V) :
    1 ≤ rooted M x y z + rooted M z x y + rooted M y z x := by
  have s₁ := M.color_symm z x
  have s₂ := M.color_symm z y
  have s₃ := M.color_symm y x
  unfold rooted indicator
  rw [s₁,s₂,s₃,M.weight_symm z x]
  cases a : M.color x y <;> cases b : M.color x z <;> cases c : M.color y z <;>
    norm_num [show Color.blue ≠ Color.red by decide] <;> first
    | linarith only [M.weight_nonneg x y,M.weight_nonneg x z,M.weight_nonneg y z]
    | linarith only [M.covers x y z (a.trans b.symm) (a.trans c.symm)]

private theorem rooted_bound (M : FiniteModel V) :
    triple M (rooted M) ≤ M.meanEdge M.weight + 1/4 := by
  let p := M.indicator .red
  let d (x : V) := expect M.vertexMass (p x)
  have inner (x y : V) :
      expect M.vertexMass (fun z => rooted M x y z) =
        M.weight x y + (d x)/2 + ((1-2*d x)/2)*p x y := by
    have hp (z : V) : rooted M x y z = (M.weight x y + p x y / 2) +
        ((1-2*p x y)/2)*p x z := by unfold rooted p; ring
    simp_rw [hp]
    rw [affineE]
    dsimp [d]
    ring
  have middle (x : V) :
      expect M.vertexMass (fun y => expect M.vertexMass (fun z => rooted M x y z)) ≤
        1/4 + expect M.vertexMass (M.weight x) := by
    simp_rw [inner,add_assoc]
    rw [addE,affineE]
    nlinarith only [sq_nonneg (d x-1/2),show expect M.vertexMass (p x) = d x from rfl]
  have hm := expect_mono M.vertexMass_nonneg middle
  have hright : expect M.vertexMass (fun x => 1/4 + expect M.vertexMass (M.weight x)) =
      1/4 + M.meanEdge M.weight := by rw [addE,constE]; rfl
  rw [hright,add_comm] at hm
  exact hm

theorem fee_pair_lower (M : FiniteModel V) : 1/24 ≤ max (M.fee .red) (M.fee .blue) := by
  let f := rooted M
  let g (x y z : V) := f z x y
  let k (x y z : V) := g z x y
  have hp := expect_mono M.vertexMass_nonneg (fun x =>
    expect_mono M.vertexMass_nonneg (fun y =>
      expect_mono M.vertexMass_nonneg (fun z => point_sum M x y z)))
  simp_rw [constE] at hp
  change 1 ≤ triple M (fun x y z => (f x y z + g x y z) + k x y z) at hp
  rw [triple_add, triple_add, show triple M k = triple M g from rotate M g,
    show triple M g = triple M f from rotate M f] at hp
  have hweights (x y : V) : M.weight x y = M.colorWeight .red x y + M.colorWeight .blue x y := by
    cases h : M.color x y <;> simp [colorWeight,h]
  have he : M.meanEdge M.weight = M.fee .red + M.fee .blue := by
    have hf : M.weight = fun x y => M.colorWeight .red x y + M.colorWeight .blue x y :=
      funext fun x => funext (hweights x)
    unfold meanEdge fee rowFee
    rw [hf]
    simp_rw [addE]
  have hr := rooted_bound M
  rw [he] at hr
  change 1 ≤ _ + _ + triple M (rooted M) at hp
  nlinarith only [hr,hp,le_max_left (M.fee .red) (M.fee .blue),le_max_right (M.fee .red) (M.fee .blue)]

theorem closure_fee_lower : ∀ v ∈ closure FiniteModel.attainable, (1/24:ℝ) ≤ max v.1 v.2 := by
  have hsub : FiniteModel.attainable ⊆ {v : Variation.Fee | (1/24:ℝ) ≤ max v.1 v.2} := by
    rintro v ⟨A,f,M,rfl⟩
    exact fee_pair_lower M
  exact fun _ hv => closure_minimal hsub (isClosed_le continuous_const (continuous_fst.max continuous_snd)) hv

/-- In the unordered finite graph this is an actual fractional packing with
the one-forty-eighth leading coefficient, including an explicit diagonal error. -/
theorem finite_fractional_lower {n : ℕ} (hn : 0 < n) (χ : Coloring (Fin n)) :
    ∃ c : Color, ∃ x : Triangle (Fin n) → ℝ, IsFractionalPacking χ c x ∧
      (n:ℝ)^2/48 - n/2 ≤ packingMass x := by
  obtain ⟨xr,wr,hr,cr,er,capr⟩ := exists_optimal_packing_cover χ .red
  obtain ⟨xb,wb,hb,cb,eb,capb⟩ := exists_optimal_packing_cover χ .blue
  let C : TwoCovers n := ⟨χ,wr,wb,cr,cb,capr,capb⟩
  have hp := fee_pair_lower (FiniteEmbedding.ofCovers hn C)
  rw [FiniteEmbedding.ofCovers_fee,FiniteEmbedding.ofCovers_fee] at hp
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rcases le_max_iff.mp hp with h|h
  · refine ⟨.red,xr,hr,?_⟩
    rw [er]
    have h' := (le_div_iff₀ (sq_pos_of_pos hn')).mp h
    simp only [C,FiniteEmbedding.TwoCovers.colorFunction, if_true, mul_one] at h'
    linarith
  · refine ⟨.blue,xb,hb,?_⟩
    rw [eb]
    have h' := (le_div_iff₀ (sq_pos_of_pos hn')).mp h
    simp only [C,FiniteEmbedding.TwoCovers.colorFunction,reduceCtorEq,if_false,mul_zero,add_zero] at h'
    linarith

/-- A single extremal value with verified interval, sharpness criterion, and
an explicit conditional transfer from fractional to integral packing. -/
theorem extremal_value_and_target :
    ∃ t : ℝ, 1/24 ≤ t ∧ t ≤ 1/10 ∧ (t,t) ∈ closure FiniteModel.attainable ∧
      (∀ v ∈ closure FiniteModel.attainable, t ≤ max v.1 v.2) ∧
      (FractionalJacobsonLowerBound ↔ t = 1/10) ∧
      (UniformTriangleRounding → (JacobsonAsymptotic ↔ t = 1/10)) := by
  obtain ⟨t,_,ht,hmem,hmin,hiff⟩ := ExtremalValue.exists_minimizing_fee
  have hlo : 1/24 ≤ t := by simpa using closure_fee_lower _ hmem
  refine ⟨t,hlo,ht,hmem,hmin,hiff,fun rounding => ?_⟩
  exact ⟨fun h => hiff.mp (fractionalLower_of_integralLower h.1),
    fun h => ⟨integralLower_of_fractionalLower rounding (hiff.mpr h),jacobson_upper_bound⟩⟩



/-! In the covering inequality, only edges of a monochromatic triangle
contribute. Retaining even the two-edge test gives a stronger benchmark
than bounding completion of every edge by one. -/

private noncomputable def gated (M : FiniteModel V) (x y z : V) : ℝ :=
  M.colorWeight .red x y * M.indicator .red x z +
    M.colorWeight .blue x y * M.indicator .blue x z

private noncomputable def mixedWedge (M : FiniteModel V) (x y z : V) : ℝ :=
  (M.indicator .red x y + (1-2*M.indicator .red x y)*M.indicator .red x z)/2

private theorem gated_point (M : FiniteModel V) (x y z : V) :
    1 ≤ (gated M x y z + mixedWedge M x y z) +
      (gated M z x y + mixedWedge M z x y) + (gated M y z x + mixedWedge M y z x) := by
  have s₁ := M.color_symm z x
  have s₂ := M.color_symm z y
  have s₃ := M.color_symm y x
  unfold gated mixedWedge indicator colorWeight
  rw [s₁,s₂,s₃,M.weight_symm z x]
  cases a : M.color x y <;> cases b : M.color x z <;> cases c : M.color y z <;>
    norm_num [show Color.blue ≠ Color.red by decide,show Color.red ≠ Color.blue by decide] <;> first
    | linarith only [M.weight_nonneg x y,M.weight_nonneg x z,M.weight_nonneg y z]
    | linarith only [M.covers x y z (a.trans b.symm) (a.trans c.symm)]

private theorem expect_smul (M : FiniteModel V) (a : ℝ) (f : V → ℝ) :
    expect M.vertexMass (fun x => a*f x) = a*expect M.vertexMass f := by
  simpa only [zero_mul,zero_add] using expect_linear M.vertexMass f f 0 a

private theorem local_gated (M : FiniteModel V) (x : V) :
    let d := expect M.vertexMass (M.indicator .red x)
    let r := M.rowFee .red x
    let b := M.rowFee .blue x
    expect M.vertexMass (fun y => expect M.vertexMass (fun z =>
      gated M x y z + mixedWedge M x y z)) = r*d + b*(1-d) + d*(1-d) := by
  let d := expect M.vertexMass (M.indicator .red x)
  have hinder (y : V) : M.indicator .blue x y = 1-M.indicator .red x y := by
    cases h : M.color x y <;> simp [indicator,h]
  have hblue : expect M.vertexMass (M.indicator .blue x) = 1-d := by
    rw [show M.indicator .blue x = _ from funext hinder]
    simpa [d,sub_eq_add_neg] using affineE M 1 (-1) (M.indicator .red x)
  have inner (y : V) : expect M.vertexMass (fun z => gated M x y z + mixedWedge M x y z) =
      (d * M.colorWeight .red x y + (1-d) * M.colorWeight .blue x y) +
        (d/2 + ((1-2*d)/2)*M.indicator .red x y) := by
    rw [addE]
    unfold gated mixedWedge
    rw [addE,expect_smul,expect_smul,hblue]
    rw [show (fun z => (M.indicator .red x y+(1-2*M.indicator .red x y)*M.indicator .red x z)/2) =
      (fun z => M.indicator .red x y / 2 + ((1-2*M.indicator .red x y)/2)*M.indicator .red x z)
      by ext z; ring]
    rw [affineE]
    dsimp [d]
    ring
  simp only [inner]
  rw [addE,expect_linear,affineE]
  change d*M.rowFee .red x+(1-d)*M.rowFee .blue x+(d/2+((1-2*d)/2)*d) = _
  ring

private theorem r_plus_b_box (M : FiniteModel V) (x : V) :
    M.rowFee .red x + M.rowFee .blue x ≤ 1 := by
  unfold rowFee
  rw [← addE]
  apply (expect_mono M.vertexMass_nonneg (g := fun _ => (1:ℝ)) _).trans (constE M 1).le
  intro y
  have hk : M.colorWeight .red x y+M.colorWeight .blue x y = M.weight x y := by
    cases h : M.color x y <;> simp [colorWeight,h]
  rw [hk]
  exact M.weight_le_one _ _

private theorem local_gated_bound (M : FiniteModel V) (x : V) :
    expect M.vertexMass (fun y => expect M.vertexMass (fun z =>
      gated M x y z + mixedWedge M x y z)) ≤
      1/4 + (3/4)*(M.rowFee .red x+M.rowFee .blue x) := by
  let d := expect M.vertexMass (M.indicator .red x)
  let r := M.rowFee .red x
  let b := M.rowFee .blue x
  have hr : 0 ≤ r := expect_nonneg M.vertexMass_nonneg (M.colorWeight_nonneg _ _)
  have hb : 0 ≤ b := expect_nonneg M.vertexMass_nonneg (M.colorWeight_nonneg _ _)
  have h₁ : r+b ≤ 1 := r_plus_b_box M x
  have h₂ : (r-b)^2 ≤ r+b := by
    nlinarith only [mul_nonneg hr hb,mul_nonneg (add_nonneg hr hb) (sub_nonneg.mpr h₁)]
  rw [local_gated]
  change r*d+b*(1-d)+d*(1-d) ≤ 1/4+(3/4)*(r+b)
  nlinarith only [h₂,sq_nonneg (d-1/2-(r-b)/2)]

/-- A two-edge completion test improves the global ordered-fee lower
bound from one twenty-fourth to one eighteenth. -/
theorem fee_pair_lower_completion (M : FiniteModel V) :
    1/18 ≤ max (M.fee .red) (M.fee .blue) := by
  let f (x y z : V) := gated M x y z + mixedWedge M x y z
  let g (x y z : V) := f z x y
  let k (x y z : V) := g z x y
  have hpoint := expect_mono M.vertexMass_nonneg (fun x =>
    expect_mono M.vertexMass_nonneg (fun y =>
      expect_mono M.vertexMass_nonneg (fun z => gated_point M x y z)))
  simp_rw [constE] at hpoint
  change 1 ≤ triple M (fun x y z => (f x y z + g x y z) + k x y z) at hpoint
  rw [triple_add,triple_add,show triple M k = triple M g from rotate M g,
    show triple M g = triple M f from rotate M f] at hpoint
  have hu := expect_mono M.vertexMass_nonneg (local_gated_bound M)
  rw [affineE,addE] at hu
  change triple M f ≤ 1/4+(3/4)*(M.fee .red+M.fee .blue) at hu
  linarith only [hpoint,hu,le_max_left (M.fee .red) (M.fee .blue),le_max_right (M.fee .red) (M.fee .blue)]

theorem closure_fee_lower_completion : ∀ v ∈ closure FiniteModel.attainable, (1/18:ℝ) ≤ max v.1 v.2 := by
  have hsub : FiniteModel.attainable ⊆ {v : Variation.Fee | (1/18:ℝ) ≤ max v.1 v.2} := by
    rintro v ⟨A,f,M,rfl⟩
    exact fee_pair_lower_completion M
  exact fun _ hv => closure_minimal hsub (isClosed_le continuous_const (continuous_fst.max continuous_snd)) hv

/-- The stronger completion bound converted to an actual fractional
packing, with the explicit embedding loss. -/
theorem finite_fractional_lower_completion {n : ℕ} (hn : 0 < n) (χ : Coloring (Fin n)) :
    ∃ c : Color, ∃ x : Triangle (Fin n) → ℝ, IsFractionalPacking χ c x ∧
      (n:ℝ)^2/36 - n/2 ≤ packingMass x := by
  obtain ⟨xr,wr,hr,cr,er,capr⟩ := exists_optimal_packing_cover χ .red
  obtain ⟨xb,wb,hb,cb,eb,capb⟩ := exists_optimal_packing_cover χ .blue
  let C : TwoCovers n := ⟨χ,wr,wb,cr,cb,capr,capb⟩
  have hp := fee_pair_lower_completion (FiniteEmbedding.ofCovers hn C)
  rw [FiniteEmbedding.ofCovers_fee,FiniteEmbedding.ofCovers_fee] at hp
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rcases le_max_iff.mp hp with h|h
  · refine ⟨.red,xr,hr,?_⟩
    rw [er]
    have h' := (le_div_iff₀ (sq_pos_of_pos hn')).mp h
    simp only [C,FiniteEmbedding.TwoCovers.colorFunction,if_true,mul_one] at h'
    linarith
  · refine ⟨.blue,xb,hb,?_⟩
    rw [eb]
    have h' := (le_div_iff₀ (sq_pos_of_pos hn')).mp h
    simp only [C,FiniteEmbedding.TwoCovers.colorFunction,reduceCtorEq,if_false,mul_zero,add_zero] at h'
    linarith


/-- Retain the second moment of the difference between the two weighted
degrees in the completion estimate. -/
theorem fee_lower_with_row_difference (M : FiniteModel V) :
    1/12 ≤ (M.fee .red+M.fee .blue)/2+
      expect M.vertexMass (fun x => (M.rowFee .red x-M.rowFee .blue x)^2)/4 := by
  let f (x y z : V) := gated M x y z + mixedWedge M x y z
  let g (x y z : V) := f z x y
  let k (x y z : V) := g z x y
  have hp := expect_mono M.vertexMass_nonneg (fun x =>
    expect_mono M.vertexMass_nonneg (fun y =>
      expect_mono M.vertexMass_nonneg (fun z => gated_point M x y z)))
  simp_rw [constE] at hp
  change 1 ≤ triple M (fun x y z => (f x y z+g x y z)+k x y z) at hp
  rw [triple_add,triple_add,show triple M k = triple M g from rotate M g,
    show triple M g = triple M f from rotate M f] at hp
  have hb (x : V) : expect M.vertexMass (fun y => expect M.vertexMass (f x y)) ≤
      1/4+(M.rowFee .red x+M.rowFee .blue x)/2+(M.rowFee .red x-M.rowFee .blue x)^2/4 := by
    change expect M.vertexMass (fun y => expect M.vertexMass
      (fun z => gated M x y z+mixedWedge M x y z)) ≤ _
    rw [local_gated]
    let d := expect M.vertexMass (M.indicator .red x)
    have h := sq_nonneg (d-1/2-(M.rowFee .red x-M.rowFee .blue x)/2)
    change M.rowFee .red x*d+M.rowFee .blue x*(1-d)+d*(1-d) ≤ _
    nlinarith only [h]
  have H := expect_mono M.vertexMass_nonneg hb
  have hdivide (g : V → ℝ) (a : ℝ) :
      expect M.vertexMass (fun x => g x/a) = (expect M.vertexMass g)/a := by
    simpa only [div_eq_mul_inv,mul_comm] using expect_smul M a⁻¹ g
  let r : V → ℝ := M.rowFee .red
  let b : V → ℝ := M.rowFee .blue
  let g : V → ℝ := fun x => (r x+b x)/2
  let d : V → ℝ := fun x => (r x-b x)^2
  let k : V → ℝ := fun x => d x/4
  change triple M f ≤ expect M.vertexMass (fun x => (1/4+g x)+k x) at H
  rw [addE M (fun x => 1/4+g x) k,addE M (fun _ => 1/4) g,constE] at H
  have hg : expect M.vertexMass g = (M.fee .red+M.fee .blue)/2 := by
    change expect M.vertexMass (fun x => (r x+b x)/2) = _
    rw [hdivide (fun x => r x+b x) 2,addE M r b]
    rfl
  have hk : expect M.vertexMass k = expect M.vertexMass d/4 := hdivide d 4
  rw [hg,hk] at H
  linarith only [H,hp]

end Jacobson.Goodman






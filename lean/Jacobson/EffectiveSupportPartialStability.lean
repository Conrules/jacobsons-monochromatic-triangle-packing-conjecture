import Jacobson.EffectiveSupportFiniteGeometry
import Jacobson.EffectiveSupportConcentration

namespace Jacobson.EffectiveSupport

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Represent a partial coloring by the cover with weight zero on its
edges and weight one on its missing edges. The colors remain those of
the original complete graph. -/
noncomputable def partialCover (adj color : V → V → Bool)
    (hAdj : ∀ u v, adj u v = adj v u) (hColor : ∀ u v, color u v = color v u)
    (hMono : NoMonochromaticTriangle adj color) : FiniteCover V where
  color := color
  weight u v := if adj u v then 0 else 1
  color_symm := hColor
  weight_symm u v := by rw [hAdj u v]
  weight_nonneg u v := by split <;> norm_num
  weight_le_one u v := by split <;> norm_num
  triangle := by
    intro u v w _ _ _ hc₁ hc₂
    cases h₁ : adj u v <;> cases h₂ : adj u w <;> cases h₃ : adj v w <;>
      first | exact (hMono h₁ h₂ h₃ ⟨hc₁,hc₂⟩).elim | norm_num [h₁,h₂,h₃]

theorem partialCover_low (adj color : V → V → Bool)
    (hAdj : ∀ u v, adj u v = adj v u) (hDiag : ∀ v, adj v v = false)
    (hColor : ∀ u v, color u v = color v u) (hMono : NoMonochromaticTriangle adj color) :
    (partialCover adj color hAdj hColor hMono).low = adj := by
  funext u v
  by_cases huv : u=v
  · subst v
    simp [FiniteCover.low,hDiag]
  · cases h : adj u v <;> norm_num [FiniteCover.low,partialCover,h,huv]

theorem partial_fiveClasses [Nonempty V] (adj color : V → V → Bool)
    (hAdj : ∀ u v, adj u v = adj v u) (hDiag : ∀ v, adj v v = false)
    (hColor : ∀ u v, color u v = color v u) (hMono : NoMonochromaticTriangle adj color)
    (hDensity : pairAverage (miss adj) ≤ 1/5+1/37600) :
    Nonempty (partialCover adj color hAdj hColor hMono).FiveClasses := by
  let G := partialCover adj color hAdj hColor hMono
  have hlo : G.low = adj := partialCover_low adj color hAdj hDiag hColor hMono
  apply G.fiveClasses
  rw [← G.missingDensity,hlo]
  linarith only [hDensity]

namespace FiniteCover.FiveClasses

variable {G : FiniteCover V} (C : G.FiveClasses)

private theorem average_sub (f g : V → ℝ) :
    average (fun v => f v-g v) = average f-average g := by
  simp only [average,sum_sub_distrib,sub_div]

private theorem average_const_mul (a : ℝ) (f : V → ℝ) :
    average (fun v => a*f v) = a*average f := by
  simp only [average,← mul_sum,mul_div_assoc]

noncomputable def deficiency (_C : G.FiveClasses) : ℝ := pairAverage (miss G.low)-1/5

noncomputable def extraMiss (v : V) : ℝ :=
  ∑ i ∈ univ.erase (C.label v), classMass C.label i*miss G.low (C.root i) v

noncomputable def greedyCharge (v : V) : ℝ :=
  C.extraMiss v + (average (miss G.low v)-rootMiss G.low C.root (C.label v))

theorem extraMiss_eq (v : V) :
    C.extraMiss v = (∑ i, classMass C.label i*miss G.low (C.root i) v)-classMass C.label (C.label v) := by
  have h : miss G.low (C.root (C.label v)) v = 1 := by
    simp [miss,flag,C.missing v]
  have hs := sum_erase_add univ (fun i => classMass C.label i*miss G.low (C.root i) v)
    (mem_univ (C.label v))
  rw [h,mul_one] at hs
  unfold extraMiss
  linarith only [hs]

theorem extraMiss_nonneg (v : V) : 0 ≤ C.extraMiss v :=
  sum_nonneg fun i _ => mul_nonneg (classMass_nonneg C.label i) (miss_nonneg _ _ _)

theorem greedyDegreeGap_nonneg (v : V) :
    0 ≤ average (miss G.low v)-rootMiss G.low C.root (C.label v) := by
  apply sub_nonneg.mpr
  unfold rootMiss
  rw [average_miss,average_miss]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (C.min_missing v)) (Nat.cast_nonneg _)

theorem greedyCharge_nonneg (v : V) : 0 ≤ C.greedyCharge v :=
  add_nonneg (C.extraMiss_nonneg v) (C.greedyDegreeGap_nonneg v)

private theorem classSquares_eq (C : G.FiveClasses) [Nonempty V] :
    squares (classMass C.label) = C.imbalance+1/5 := by
  unfold imbalance
  rw [centered_squares,show total (classMass C.label) = 1 from classMass_sum C.label]
  ring

/-- The two nonnegative parts of the greedy charge have precisely the
remaining mass after paying for the greedy class imbalance. -/
theorem greedyCharge_average [Nonempty V] :
    average C.greedyCharge = C.deficiency-C.imbalance := by
  unfold greedyCharge
  simp only [average_add,average_sub,C.extraMiss_eq,average_sum,average_const_mul,
    ← classMass_mul C.label]
  have hs := C.classSquares_eq
  unfold squares at hs
  have hm (i : Fin 5) : average (miss G.low (C.root i)) = rootMiss G.low C.root i := rfl
  simp only [hm,← pow_two,deficiency,pairAverage]
  linarith only [hs]

theorem extraMiss_ge_of_bad (v : V) (hv : ¬ good G.low C.root C.label v)
    {d : ℝ} (hd : ∀ i, d ≤ classMass C.label i) : d ≤ C.extraMiss v := by
  obtain ⟨i,hi,hm⟩ : ∃ i, i ≠ C.label v ∧ G.low (C.root i) v = false := by
    by_contra hn
    apply hv
    intro i hi
    cases h : G.low (C.root i) v
    · exact (hn ⟨i,hi,h⟩).elim
    · rfl
  apply (hd i).trans
  calc
    _ = classMass C.label i*miss G.low (C.root i) v := by simp [miss,flag,hm]
    _ ≤ _ := Finset.single_le_sum (fun i _ =>
      mul_nonneg (classMass_nonneg C.label i) (miss_nonneg _ _ _))
      (Finset.mem_erase.2 ⟨hi,Finset.mem_univ i⟩)

theorem greedyCharge_ge_of_bad (v : V) (hv : ¬ good G.low C.root C.label v)
    {d : ℝ} (hd : ∀ i, d ≤ classMass C.label i) : d ≤ C.greedyCharge v :=
  (C.extraMiss_ge_of_bad v hv hd).trans (le_add_of_nonneg_right (C.greedyDegreeGap_nonneg v))

theorem excessRootMiss_le [Nonempty V] {d : ℝ} (hd₀ : 0 < d)
    (hd : ∀ i, d ≤ classMass C.label i) :
    (∑ i, (rootMiss G.low C.root i-classMass C.label i)) ≤ (C.deficiency-C.imbalance)/d := by
  apply (le_div_iff₀ hd₀).2
  have h (i : Fin 5) : 0 ≤ rootMiss G.low C.root i-classMass C.label i :=
    sub_nonneg.mpr (classMass_le_rootMiss G.low C.root C.label C.missing i)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 5))) =>
    mul_le_mul_of_nonneg_right (hd i) (h i)
  rw [← mul_sum] at hsum
  simp only [mul_sub,sum_sub_distrib,← pow_two] at hsum
  have hc := classMass_rootMiss_le G.low C.root C.label C.min_missing
  have hs := C.classSquares_eq
  rw [← squares] at hsum
  unfold deficiency pairAverage
  rw [sum_sub_distrib,sub_mul]
  nlinarith only [hsum,hc,hs]

theorem classDeviation_le [Nonempty V] (i : Fin 5) :
    |classMass C.label i-1/5| ≤ √(4/5*C.imbalance) := by
  let a := classMass C.label
  let mirror (i : Fin 5) := 2/5-a i
  have ht : total a = 1 := classMass_sum C.label
  have hm : total mirror = 1 := by
    unfold total mirror
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    change _ - total a = 1
    rw [ht]
    norm_num
  have hs (j : Fin 5) : centered mirror j = -centered a j := by
    unfold centered mirror
    rw [ht,hm]
    ring
  have he : squares (centered mirror) = C.imbalance := by
    change (∑ j, centered mirror j ^ 2) = ∑ j, centered a j ^ 2
    simp only [hs,neg_sq]
  have hlo := each_class_lower a ht i
  have hhi := each_class_lower mirror hm i
  rw [he] at hhi
  change 1/5-√(4/5*C.imbalance) ≤ a i at hlo
  dsimp only [mirror] at hhi
  apply abs_le.2
  constructor <;> linarith only [hlo,hhi]

#print axioms partial_fiveClasses
#print axioms greedyCharge_average
#print axioms excessRootMiss_le
#print axioms classDeviation_le

private theorem average_const [Nonempty V] (a : ℝ) : average (fun _ : V => a) = a := by
  simpa only [mul_one,average_one] using average_const_mul a (fun _ : V => 1)

private theorem pair_sub (f g : V → V → ℝ) :
    pairAverage (fun u v => f u v-g u v) = pairAverage f-pairAverage g := by
  unfold pairAverage
  simp_rw [average_sub]

private theorem pair_swap (f : V → V → ℝ) :
    pairAverage (fun u v => f v u) = pairAverage f := by
  simp only [Sampling.pairAverage_eq_pair_sum,Fintype.sum_prod_type]
  rw [sum_comm]

private theorem pair_prod (f g : V → ℝ) :
    pairAverage (fun u v => f u*g v) = average f*average g := by
  unfold pairAverage
  simp only [average_const_mul]
  rw [mul_comm]
  simp_rw [mul_comm (f _) (average g)]
  exact average_const_mul (average g) f

private theorem pair_sum {I : Type*} [Fintype I] (f : I → V → V → ℝ) :
    pairAverage (fun u v => ∑ i, f i u v) = ∑ i, pairAverage (f i) := by
  unfold pairAverage
  simp only [average_sum]

abbrev IsGood (v : V) : Prop := good G.low C.root C.label v

noncomputable def insideGood (u v : V) : ℝ :=
  flag (C.IsGood u ∧ C.IsGood v ∧ C.label u=C.label v)

noncomputable def missingGoodCross (u v : V) : ℝ :=
  flag (C.IsGood u ∧ C.IsGood v ∧ C.label u≠C.label v ∧ G.low u v=false)

noncomputable def wrongToGood (x : V) (i : Fin 5) : ℝ :=
  average (fun y => flag (C.IsGood y ∧ i≠C.label y ∧ G.color x y≠Pentagon.red i (C.label y)))

noncomputable def missingToGood (x : V) : ℝ :=
  average (fun y => flag (C.IsGood y ∧ G.low x y=false))

noncomputable def wrongOfLabel (_C : G.FiveClasses) (lab : V → Fin 5) (u v : V) : ℝ :=
  flag (lab u≠lab v ∧ G.color u v≠Pentagon.red (lab u) (lab v))

noncomputable def wrongMass (lab : V → Fin 5) : ℝ := pairAverage (C.wrongOfLabel lab)/2

private theorem insideGood_eq (u v : V) :
    C.insideGood u v = ∑ i : Fin 5,
      flag (C.label u=i ∧ C.IsGood u)*flag (C.label v=i ∧ C.IsGood v) := by
  rw [sum_eq_single (C.label u)]
  · by_cases h : C.label u=C.label v <;> by_cases hu : C.IsGood u <;>
      by_cases hv : C.IsGood v <;> simp [insideGood,flag,hu,hv,h,Ne.symm]
  · intro i _ h
    simp [flag,h,Ne.symm]
  · simp

private theorem insideGood_mass :
    pairAverage C.insideGood = squares C.mass := by
  simp only [show C.insideGood = _ from funext fun u => funext fun v => C.insideGood_eq u v,
    pair_sum,pair_prod,squares,pow_two,mass,goodMass]

private theorem goodSquares_lower [Nonempty V] : (1-C.bad)^2/5 ≤ squares C.mass := by
  have hn : 0 ≤ squares (centered C.mass) :=
    Finset.sum_nonneg fun i _ => sq_nonneg (centered C.mass i)
  have ht : total C.mass = 1-C.bad := goodMass_sum G.low C.root C.label
  rw [centered_squares,ht] at hn
  linarith only [hn]

/-- Only edges between distinct good classes contribute to this missing
cross-edge budget. Missing loops are included in the internal term. -/
theorem missingGoodCross_budget [Nonempty V] :
    pairAverage C.missingGoodCross/2 ≤ C.deficiency/2+C.bad/5 := by
  have h := pairAverage_mono (f := fun u v => C.insideGood u v+C.missingGoodCross u v)
    (g := miss G.low) (fun u v => by
    by_cases hu : C.IsGood u <;> by_cases hv : C.IsGood v
    · by_cases he : C.label u=C.label v
      · have hl := C.sameClass_not_low hu hv he
        simp [insideGood,missingGoodCross,miss,flag,hu,hv,he,hl]
      · simp [insideGood,missingGoodCross,miss,flag,hu,hv,he]
    all_goals simpa [insideGood,missingGoodCross,flag,hu,hv] using miss_nonneg G.low u v)
  rw [pairAverage_add,C.insideGood_mass] at h
  have he : pairAverage (miss G.low) = 1/5+C.deficiency := by unfold deficiency; ring
  rw [he] at h
  nlinarith only [h,C.goodSquares_lower,sq_nonneg C.bad]

theorem deficiency_ge_imbalance [Nonempty V] : C.imbalance ≤ C.deficiency := by
  have h := C.greedyBounds.T_bound
  unfold deficiency
  rw [G.missingDensity]
  linarith only [h]

theorem imbalance_nonneg : 0 ≤ C.imbalance := by
  change 0 ≤ ∑ i : Fin 5, (centered (classMass C.label) i)^2
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- These rational choices give, uniformly over the possible values of
the greedy imbalance, the single neighborhood used in the English proof. -/
theorem small_greedy_bounds [Nonempty V] (hE : C.deficiency ≤ 1/37600) :
    (∀ i, |classMass C.label i-1/5| < 47/10000) ∧
    (∑ i, (rootMiss G.low C.root i-classMass C.label i)) < 14/100000 ∧
    C.bad < 14/100000 ∧
    (∀ i, 19516/100000 ≤ C.mass i ∧ C.mass i ≤ 2047/10000) := by
  have ha (i : Fin 5) : |classMass C.label i-1/5| < 47/10000 := by
    apply (C.classDeviation_le i).trans_lt
    apply (Real.sqrt_lt' (by norm_num)).2
    linarith only [C.deficiency_ge_imbalance,hE]
  have hd (i : Fin 5) : (1953:ℝ)/10000 ≤ classMass C.label i := by
    have h := (abs_lt.mp (ha i)).1
    linarith only [h]
  have hex := C.excessRootMiss_le (by norm_num) hd
  have hΔ : (∑ i, (rootMiss G.low C.root i-classMass C.label i)) < 14/100000 := by
    apply hex.trans_lt
    apply (div_lt_iff₀ (by norm_num)).2
    linarith only [C.imbalance_nonneg,hE]
  have hb := badMass_le_rootMiss_sum G.low C.root C.label C.missing
  have hDs : (∑ i, (rootMiss G.low C.root i-classMass C.label i)) =
      (∑ i, rootMiss G.low C.root i)-1 := by simp only [sum_sub_distrib,classMass_sum]
  have hB : C.bad < 14/100000 := by
    rw [hDs] at hΔ
    exact hb.trans_lt hΔ
  refine ⟨ha,hΔ,hB,?_⟩
  intro i
  have hUpper (j : Fin 5) : C.mass j ≤ classMass C.label j :=
    goodMass_le_classMass G.low C.root C.label j
  have hSum : ∑ j, (classMass C.label j-C.mass j) = C.bad := by
    rw [sum_sub_distrib,classMass_sum,show ∑ j, C.mass j = 1-C.bad from
      goodMass_sum G.low C.root C.label]
    ring
  have hPart : classMass C.label i-C.mass i ≤ C.bad := by
    rw [← hSum]
    exact single_le_sum (fun j _ => sub_nonneg.mpr (hUpper j)) (mem_univ i)
  have hU := (abs_lt.mp (ha i)).2
  exact ⟨by linarith only [hB,hPart,hd i],by linarith only [hUpper i,hU]⟩

private theorem label_mass_change [Nonempty V] (lab : V → Fin 5)
    (hSame : ∀ x, C.IsGood x → lab x=C.label x) (i : Fin 5) :
    |classMass lab i-classMass C.label i| ≤ C.bad := by
  have h (x : V) :
      - flag (¬ C.IsGood x) ≤ flag (lab x=i)-flag (C.label x=i) ∧
      flag (lab x=i)-flag (C.label x=i) ≤ flag (¬ C.IsGood x) := by
    by_cases hg : C.IsGood x
    · simp [flag,hg,hSame x hg]
    · by_cases h₁ : lab x=i <;> by_cases h₂ : C.label x=i <;> norm_num [flag,hg,h₁,h₂]
  have h₁ := average_mono (fun x => (h x).1)
  have h₂ := average_mono (fun x => (h x).2)
  simp only [average_sub] at h₁ h₂
  have hn : (average fun x => -flag (¬ C.IsGood x)) = -C.bad := by
    simpa only [neg_one_mul,bad,badMass] using average_const_mul (-1) (fun x => flag (¬ C.IsGood x))
  rw [hn] at h₁
  exact abs_le.2 ⟨h₁,h₂⟩

private theorem wrongOfLabel_symm (lab : V → Fin 5) (u v : V) :
    C.wrongOfLabel lab u v = C.wrongOfLabel lab v u := by
  unfold wrongOfLabel
  rw [G.color_symm v u,Pentagon.red_symmetric (lab v) (lab u)]
  simp only [ne_comm (a := lab v) (b := lab u)]

/-- The observed within-class mass and the pointwise missing-edge charge
pay for the actual wrong cross edges after bad vertices are assigned. -/
theorem reassigned_wrong_budget [Nonempty V] (lab : V → Fin 5)
    (hSame : ∀ x, C.IsGood x → lab x=C.label x) (c : ℝ) (hc : 0 ≤ c)
    (hLocal : ∀ x, ¬ C.IsGood x →
      1/5+C.wrongToGood x (lab x)-C.missingToGood x ≤ c*C.greedyCharge x) :
    C.wrongMass lab ≤ C.deficiency/2+c*(C.deficiency-C.imbalance)+(2/5)*C.bad^2 := by
  let comp (u v : V) : ℝ :=
    if ¬ C.IsGood u ∧ C.IsGood v then C.wrongOfLabel lab u v-miss G.low u v else 0
  let bb (u v : V) : ℝ := flag (¬ C.IsGood u)*flag (¬ C.IsGood v)
  have hp (u v : V) :
      C.wrongOfLabel lab u v ≤ miss G.low u v-C.insideGood u v+comp u v+comp v u+bb u v := by
    by_cases hu : C.IsGood u <;> by_cases hv : C.IsGood v
    · by_cases he : C.label u=C.label v
      · have hlo := C.sameClass_not_low hu hv he
        simp [wrongOfLabel,insideGood,comp,bb,flag,miss,hu,hv,hlo,he,hSame u hu,hSame v hv]
      · by_cases hw : G.color u v=Pentagon.red (C.label u) (C.label v)
        · simpa [wrongOfLabel,insideGood,comp,bb,flag,hu,hv,he,hw,hSame u hu,hSame v hv] using
            miss_nonneg G.low u v
        · have hlo := C.wrongCross_not_low hu hv he hw
          simp [wrongOfLabel,insideGood,comp,bb,flag,miss,hu,hv,hlo,he,hw,hSame u hu,hSame v hv]
    · simp [insideGood,comp,bb,flag,hu,hv,C.wrongOfLabel_symm lab u v,G.low_symm u v,miss]
    · simp [insideGood,comp,bb,flag,hu,hv]
    · have hw : C.wrongOfLabel lab u v ≤ 1 := by unfold wrongOfLabel flag; split <;> norm_num
      have hm := miss_nonneg G.low u v
      simp [insideGood,comp,bb,flag,hu,hv]
      linarith only [hw,hm]
  have H := pairAverage_mono hp
  simp only [pairAverage_add,pair_sub,C.insideGood_mass,pair_swap comp] at H
  have hbb : pairAverage bb = C.bad^2 := by
    simpa only [bb,pow_two,bad,badMass] using
      (pair_prod (fun x => flag (¬ C.IsGood x)) (fun x => flag (¬ C.IsGood x)))
  have hcomp (u : V) : average (comp u) =
      if ¬ C.IsGood u then C.wrongToGood u (lab u)-C.missingToGood u else 0 := by
    by_cases hu : C.IsGood u
    · simp [comp,hu]
    · simp only [hu,not_false_eq_true,if_true]
      unfold wrongToGood missingToGood
      rw [← average_sub]
      apply congrArg average
      funext v
      by_cases hv : C.IsGood v
      · simp [comp,wrongOfLabel,missingToGood,wrongToGood,miss,flag,hu,hv,hSame v hv]
      · simp [comp,flag,hu,hv]
  have hav : pairAverage comp + C.bad/5 ≤ c*average C.greedyCharge := by
    have hx : (fun u => average (comp u)+flag (¬ C.IsGood u)/5) =
        fun u => if ¬ C.IsGood u then 1/5+C.wrongToGood u (lab u)-C.missingToGood u else 0 := by
      funext u
      rw [hcomp]
      by_cases hu : C.IsGood u <;> simp only [hu,flag,not_false_eq_true,not_true_eq_false,if_true,if_false] <;> ring
    have he : average (fun u => flag (¬ C.IsGood u)/5)=C.bad/5 := by
      have hn : (fun u : V => flag (¬ C.IsGood u)/5) = fun u => (1/5)*flag (¬ C.IsGood u) := by
        funext u
        ring
      rw [hn,average_const_mul]
      change (1/5)*C.bad = C.bad/5
      ring
    have h := average_mono (f := fun u => average (comp u)+flag (¬ C.IsGood u)/5)
      (g := fun u => c*C.greedyCharge u) (fun u => by
      change (fun u => average (comp u)+flag (¬ C.IsGood u)/5) u ≤ _
      rw [hx]
      by_cases hu : C.IsGood u
      · simpa only [hu,not_true_eq_false,if_false] using mul_nonneg hc (C.greedyCharge_nonneg u)
      · simpa only [hu,not_false_eq_true,if_true] using hLocal u hu)
    rw [average_add,he,average_const_mul] at h
    exact h
  rw [hbb] at H
  rw [C.greedyCharge_average] at hav
  have hS := C.goodSquares_lower
  change pairAverage (C.wrongOfLabel lab)/2 ≤ _
  unfold deficiency at hav ⊢
  nlinarith only [H,hav,hS]

theorem exists_partition_of_greedy_charges [Nonempty V] (hE : C.deficiency ≤ 1/37600)
    (hLocal : ∀ x, ¬ C.IsGood x → ∃ i, 1/5+C.wrongToGood x i-C.missingToGood x ≤ (7/10)*C.greedyCharge x) :
    ∃ lab : V → Fin 5, (∀ i, |classMass lab i-1/5| < 53/10000) ∧ C.wrongMass lab < 505/10000000 := by
  classical
  let lab (x : V) := if h : C.IsGood x then C.label x else (hLocal x h).choose
  have hSame (x : V) (hx : C.IsGood x) : lab x=C.label x := dif_pos hx
  have hPay (x : V) (hx : ¬ C.IsGood x) :
      1/5+C.wrongToGood x (lab x)-C.missingToGood x ≤ (7/10)*C.greedyCharge x := by
    rw [show lab x = (hLocal x hx).choose from dif_neg hx]
    exact (hLocal x hx).choose_spec
  obtain ⟨ha,_,hb,_⟩ := C.small_greedy_bounds hE
  refine ⟨lab,fun i => ?_,?_⟩
  · have hDif := C.label_mass_change lab hSame i
    calc
      _ ≤ |classMass lab i-classMass C.label i|+|classMass C.label i-1/5| := abs_sub_le _ _ _
      _ < _ := by linarith only [hDif,ha i,hb]
  have hWrong := C.reassigned_wrong_budget lab hSame (7/10) (by norm_num) hPay
  have hbad₀ : 0 ≤ C.bad := average_nonneg fun _ => flag_nonneg _
  have hbadSq := pow_le_pow_left₀ hbad₀ hb.le 2
  nlinarith only [hWrong,C.imbalance_nonneg,hbadSq,hE]

#print axioms missingGoodCross_budget
#print axioms small_greedy_bounds
#print axioms reassigned_wrong_budget
#print axioms exists_partition_of_greedy_charges

noncomputable def goodNeighborMass (x : V) (i : Fin 5) (color : Bool) : ℝ :=
  average (fun y => flag (C.label y=i ∧ C.IsGood y ∧ G.low x y=true ∧ G.color x y=color))

noncomputable def goodLowDegree (x : V) (i : Fin 5) : ℝ :=
  average (fun y => flag (C.label y=i ∧ C.IsGood y ∧ G.low x y=true))

noncomputable def tagged (x : V) (i : Fin 5) (color : Bool) : Bool :=
  decide ((65:ℝ)/10000 ≤ C.goodNeighborMass x i color)

private def taggedClasses (tags : Fin 5 → Bool → Bool) : Finset (Fin 5) :=
  univ.filter (fun i => tags i true || tags i false)

private theorem flag_mul_flag (P Q : Prop) [Decidable P] [Decidable Q] :
    flag P * flag Q = flag (P∧Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [flag,hp,hq]

theorem goodLowDegree_eq (x : V) (i : Fin 5) :
    C.goodLowDegree x i = C.goodNeighborMass x i true+C.goodNeighborMass x i false := by
  unfold goodLowDegree goodNeighborMass
  rw [← average_add]
  apply congrArg average
  funext y
  cases hb : G.color x y <;> simp [flag,hb]

theorem goodLowDegree_le (x : V) (i : Fin 5) : C.goodLowDegree x i ≤ C.mass i := by
  apply average_mono
  intro y
  by_cases he : C.label y=i ∧ C.IsGood y
  · cases ha : G.low x y <;> simp [flag,he,ha,and_assoc]
  · have hn : ¬ (C.label y=i ∧ C.IsGood y ∧ G.low x y=true) :=
      fun h => he ⟨h.1,h.2.1⟩
    simp [flag,he,hn]

private theorem goodLowDegree_le_untagged (x : V) (i : Fin 5)
    (h : i ∉ taggedClasses (C.tagged x)) : C.goodLowDegree x i ≤ 2*(65/10000) := by
  have he : ¬ (C.tagged x i true=true ∨ C.tagged x i false=true) := by
    simpa only [taggedClasses,mem_filter,mem_univ,true_and,Bool.or_eq_true] using h
  have h₁ : C.goodNeighborMass x i true < 65/10000 := by
    exact lt_of_not_ge fun h => he (Or.inl (decide_eq_true h))
  have h₂ : C.goodNeighborMass x i false < 65/10000 := by
    exact lt_of_not_ge fun h => he (Or.inr (decide_eq_true h))
  rw [C.goodLowDegree_eq]
  linarith only [h₁,h₂]

/-- A pair of conflicting tags would force both orientations of an entire
rectangle of good-class cross edges to be missing. -/
theorem no_conflicting_tags [Nonempty V] (hE : C.deficiency ≤ 1/37600) (x : V)
    (i j : Fin 5) (hij : i≠j) :
    ¬ (C.tagged x i (Pentagon.red i j)=true ∧ C.tagged x j (Pentagon.red i j)=true) := by
  rintro ⟨hi,hj⟩
  let color := Pentagon.red i j
  let U (u : V) := C.label u=i ∧ C.IsGood u ∧ G.low x u=true ∧ G.color x u=color
  let W (v : V) := C.label v=j ∧ C.IsGood v ∧ G.low x v=true ∧ G.color x v=color
  have hcross (u v : V) (hu : U u) (hv : W v) : C.missingGoodCross u v = 1 := by
    have he : C.label u≠C.label v := by rw [hu.1,hv.1]; exact hij
    have hmiss : G.low u v=false := by
      by_cases hc : G.color u v=color
      · apply Bool.eq_false_of_not_eq_true
        intro hUV
        exact G.no_mono_low hu.2.2.1 hv.2.2.1 hUV
          ⟨hu.2.2.2.trans hv.2.2.2.symm,hu.2.2.2.trans hc.symm⟩
      · apply C.wrongCross_not_low hu.2.1 hv.2.1 he
        rwa [hu.1,hv.1]
    simp [missingGoodCross,flag,hu.2.1,hv.2.1,he,hmiss]
  have hsym (u v : V) : C.missingGoodCross u v = C.missingGoodCross v u := by
    unfold missingGoodCross
    rw [G.low_symm v u]
    simp only [ne_comm (a := C.label v)]
    simp only [and_left_comm (a := C.IsGood v) (b := C.IsGood u)]
  have hrect (u v : V) :
      flag (U u)*flag (W v)+flag (W u)*flag (U v) ≤ C.missingGoodCross u v := by
    simp only [flag_mul_flag]
    by_cases h : U u ∧ W v
    · have h' : ¬ (W u ∧ U v) := fun hn => hij (h.1.1.symm.trans hn.1.1)
      rw [hcross u v h.1 h.2]
      norm_num [flag,h,h']
    · by_cases h' : W u ∧ U v
      · rw [hsym,hcross v u h'.2 h'.1]
        norm_num [flag,h,h']
      · simpa only [missingGoodCross,flag,if_neg h,if_neg h',add_zero] using
          flag_nonneg (C.IsGood u ∧ C.IsGood v ∧ C.label u≠C.label v ∧ G.low u v=false)
  have H := pairAverage_mono hrect
  rw [pairAverage_add,pair_prod,pair_prod] at H
  change C.goodNeighborMass x i color*C.goodNeighborMass x j color+
    C.goodNeighborMass x j color*C.goodNeighborMass x i color ≤ pairAverage C.missingGoodCross at H
  have h₁ : (65:ℝ)/10000 ≤ C.goodNeighborMass x i color := of_decide_eq_true hi
  have h₂ : (65:ℝ)/10000 ≤ C.goodNeighborMass x j color := of_decide_eq_true hj
  have hp := mul_le_mul h₁ h₂ (by norm_num) (by linarith only [h₁] : 0 ≤ C.goodNeighborMass x i color)
  have hb := (C.small_greedy_bounds hE).2.2.1
  nlinarith only [H,hp,C.missingGoodCross_budget,hb,hE]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem classify_tags :
    ∀ tags : Fin 5 → Bool → Bool,
      (∀ i j : Fin 5, i≠j → ¬ (tags i (Pentagon.red i j)=true ∧ tags j (Pentagon.red i j)=true)) →
      (taggedClasses tags).card ≤ 3 ∨
        ∃ i : Fin 5, ∀ j : Fin 5, ∀ c : Bool, tags j c=true ↔ j≠i ∧ c=Pentagon.red i j := by
  decide

#print axioms no_conflicting_tags
#print axioms classify_tags

private theorem average_sum_in (A : Finset (Fin 5)) (f : Fin 5 → V → ℝ) :
    average (fun y => ∑ i ∈ A, f i y) = ∑ i ∈ A, average (f i) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [sum_insert hi,average_add,ih]

private theorem mean_good_indicator [Nonempty V] :
    average (fun y => flag (C.IsGood y)) = 1-C.bad := by
  have he (y : V) : flag (C.IsGood y)+flag (¬ C.IsGood y) = 1 := by
    by_cases h : C.IsGood y <;> simp [flag,h]
  have h := congrArg average (funext he)
  rw [average_add,average_one] at h
  change _+C.bad = 1 at h
  linarith only [h]

private theorem goodLowDegree_sum (x : V) :
    (∑ i, C.goodLowDegree x i) = average (fun y => flag (C.IsGood y ∧ G.low x y=true)) := by
  unfold goodLowDegree
  rw [← average_sum]
  apply congrArg average
  funext y
  rw [sum_eq_single (C.label y)]
  · simp [flag]
  · intro i _ hi
    simp [flag,Ne.symm hi]
  · simp

private theorem missingToGood_eq [Nonempty V] (x : V) :
    C.missingToGood x = 1-C.bad-∑ i, C.goodLowDegree x i := by
  have he (y : V) : flag (C.IsGood y ∧ G.low x y=false)+flag (C.IsGood y ∧ G.low x y=true) =
      flag (C.IsGood y) := by cases h : G.low x y <;> simp [flag,h]
  have hh := congrArg average (funext he)
  rw [average_add,C.mean_good_indicator,← C.goodLowDegree_sum x] at hh
  unfold missingToGood
  linarith only [hh]

private theorem few_tag_degree_bound [Nonempty V] (hE : C.deficiency ≤ 1/37600) (x : V)
    (ht : (taggedClasses (C.tagged x)).card ≤ 3) :
    (∑ i, C.goodLowDegree x i) ≤ 3*(2047/10000)+4*(65/10000) := by
  let A := taggedClasses (C.tagged x)
  have hb (i : Fin 5) : C.goodLowDegree x i ≤
      if i ∈ A then (2047:ℝ)/10000 else 2*(65/10000) := by
    by_cases h : i ∈ A
    · rw [if_pos h]
      exact (C.goodLowDegree_le x i).trans ((C.small_greedy_bounds hE).2.2.2 i).2
    · rw [if_neg h]
      exact C.goodLowDegree_le_untagged x i h
  have hs : (∑ i : Fin 5, if i ∈ A then (2047:ℝ)/10000 else 2*(65/10000)) =
      (A.card:ℝ)*(2047/10000)+(5-(A.card:ℝ))*2*(65/10000) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => i∈A)
      (fun i => if i∈A then (2047:ℝ)/10000 else 2*(65/10000))]
    have h₁ : univ.filter (fun i => i∈A) = A := by ext i; simp
    have h₂ : (univ.filter (fun i => i∉A) : Finset (Fin 5)).card = 5-A.card := by
      rw [show (univ.filter (fun i => i∉A) : Finset (Fin 5)) = univ \ A by
        ext i; simp,card_sdiff,inter_univ,card_univ,Fintype.card_fin]
    have hA : A.card ≤ 5 := by simpa using Finset.card_le_univ A
    simp only [h₁]
    have e₁ : (∑ i ∈ A, if i∈A then (2047:ℝ)/10000 else 2*(65/10000)) =
        A.card*((2047:ℝ)/10000) := by
      rw [sum_congr rfl (fun i hi => if_pos hi),sum_const,nsmul_eq_mul]
    have e₂ : (∑ i ∈ univ.filter (fun i => i∉A), if i∈A then (2047:ℝ)/10000 else 2*(65/10000)) =
        (5-(A.card:ℝ))*2*(65/10000) := by
      rw [sum_congr rfl (fun i hi => if_neg (mem_filter.mp hi).2),sum_const,nsmul_eq_mul,h₂,
        Nat.cast_sub hA]
      push_cast
      ring
    rw [e₁,e₂]
  apply (sum_le_sum fun i _ => hb i).trans
  rw [hs]
  have hA : (A.card:ℝ) ≤ 3 := by exact_mod_cast ht
  linarith only [hA]

private theorem two_wrong_labels_both_colors :
    ∀ (j : Fin 5) (c : Bool),
      (∑ i : Fin 5, if i≠j ∧ c≠Pentagon.red i j then (1:ℕ) else 0) = 2 := by decide

private theorem exists_best_label [Nonempty V] (x : V) :
    ∃ i, C.wrongToGood x i ≤ (2/5)*(1-C.bad) := by
  have hp (y : V) : (∑ i : Fin 5,
      flag (C.IsGood y ∧ i≠C.label y ∧ G.color x y≠Pentagon.red i (C.label y))) =
      2*flag (C.IsGood y) := by
    by_cases h : C.IsGood y
    · have he := two_wrong_labels_both_colors (C.label y) (G.color x y)
      have H := congrArg (Nat.cast : ℕ → ℝ) he
      simpa only [Nat.cast_sum,apply_ite (Nat.cast : ℕ → ℝ),Nat.cast_one,Nat.cast_zero,
        Nat.cast_ofNat, flag,h,true_and,mul_one,if_true] using H
    · simp [flag,h]
  have hs : (∑ i, C.wrongToGood x i) = 2*(1-C.bad) := by
    unfold wrongToGood
    rw [← average_sum]
    simp only [hp,average_const_mul,C.mean_good_indicator]
  by_contra! hn
  have H := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset (Fin 5))) univ_nonempty
    (fun i _ => hn i)
  simp only [hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at H
  linarith only [H]

private theorem few_tag_charge [Nonempty V] (hE : C.deficiency ≤ 1/37600) (x : V)
    (hx : ¬ C.IsGood x) (ht : (taggedClasses (C.tagged x)).card ≤ 3) :
    ∃ i, 1/5+C.wrongToGood x i-C.missingToGood x ≤ (7/10)*C.greedyCharge x := by
  obtain ⟨i,hi⟩ := C.exists_best_label x
  obtain ⟨ha,hroot,hb,_⟩ := C.small_greedy_bounds hE
  have hdmin (j : Fin 5) : (1953:ℝ)/10000 ≤ classMass C.label j := by
    linarith only [(abs_lt.mp (ha j)).1]
  have haMax (j : Fin 5) : classMass C.label j ≤ 2047/10000 := by
    linarith only [(abs_lt.mp (ha j)).2]
  have hMiss : rootMiss G.low C.root (C.label x) ≤ 2047/10000+14/100000 := by
    have le_sum : rootMiss G.low C.root (C.label x)-classMass C.label (C.label x) ≤
        ∑ j, (rootMiss G.low C.root j-classMass C.label j) := by
      apply single_le_sum (f := fun j => rootMiss G.low C.root j-classMass C.label j) _
        (mem_univ (C.label x))
      intro j _
      exact sub_nonneg.mpr (classMass_le_rootMiss G.low C.root C.label C.missing j)
    linarith only [haMax (C.label x), le_sum, hroot]
  have h_good := C.few_tag_degree_bound hE x ht
  have h_missing : C.missingToGood x ≤ average (miss G.low x) := by
    apply average_mono
    intro y
    by_cases hy : C.IsGood y <;> simp [miss,flag,hy] <;> split <;> norm_num
  have h_D : 1-C.bad-(3*(2047/10000)+4*(65/10000)) ≤ C.missingToGood x := by
    rw [C.missingToGood_eq]
    linarith only [h_good]
  have h_extra := C.extraMiss_ge_of_bad x hx hdmin
  have h_charge : (1953:ℝ)/10000+15492/100000 ≤ C.greedyCharge x := by
    unfold greedyCharge
    linarith only [h_extra,h_D,h_missing,hMiss,hb]
  exact ⟨i, by linarith only [hi,h_D,h_charge,hb]⟩

private theorem opposite_color (a b : Bool) : (a = !b) ↔ a ≠ b := by cases a <;> cases b <;> decide

private theorem missing_good_class_eq (x : V) (i : Fin 5) :
    (average fun y => flag (C.label y=i ∧ C.IsGood y ∧ G.low x y=false)) =
      C.mass i-C.goodLowDegree x i := by
  have hp (y : V) : flag (C.label y=i ∧ C.IsGood y ∧ G.low x y=false)+
      flag (C.label y=i ∧ C.IsGood y ∧ G.low x y=true) =
      flag (C.label y=i ∧ C.IsGood y) := by cases h : G.low x y <;> simp [flag,h]
  have h := congrArg average (funext hp)
  rw [average_add] at h
  exact eq_sub_of_add_eq h

private theorem four_tag_low_wrong_bound (x : V) (i : Fin 5) :
    C.wrongToGood x i-C.missingToGood x ≤
      (∑ j ∈ univ.erase i, C.goodNeighborMass x j (!(Pentagon.red i j)))-
      (C.mass i-C.goodLowDegree x i) := by
  classical
  let t (j : Fin 5) (y : V) := flag (C.label y=j ∧ C.IsGood y ∧ G.low x y=true ∧
    G.color x y=!(Pentagon.red i j))
  have hs (y : V) : (∑ j ∈ univ.erase i, t j y) =
      flag (C.label y≠i ∧ C.IsGood y ∧ G.low x y=true ∧ G.color x y≠Pentagon.red i (C.label y)) := by
    by_cases hy : C.label y=i
    · rw [sum_eq_zero]
      · simp [flag,hy]
      · intro j hj
        have hji := (mem_erase.mp hj).1
        simp [t,flag,hy,Ne.symm hji]
    · rw [sum_eq_single_of_mem (C.label y) (mem_erase.2 ⟨hy,mem_univ _⟩)]
      · simp [t,flag,hy,opposite_color]
      · intro j _ hj
        simp [t,flag,Ne.symm hj]
  have hpoint (y : V) :
      flag (C.IsGood y ∧ i≠C.label y ∧ G.color x y≠Pentagon.red i (C.label y))-
      flag (C.IsGood y ∧ G.low x y=false) ≤
      (∑ j ∈ univ.erase i,t j y)-
      flag (C.label y=i ∧ C.IsGood y ∧ G.low x y=false) := by
    rw [hs]
    by_cases hgood : C.IsGood y <;> by_cases hsame : C.label y=i <;>
      cases hlow : G.low x y <;> by_cases hcolor : G.color x y=Pentagon.red i (C.label y) <;>
      norm_num [flag,hgood,hsame,Ne.symm,hlow,hcolor]
  have h := average_mono hpoint
  rw [average_sub,average_sub,average_sum_in,C.missing_good_class_eq x i] at h
  exact h

private theorem four_tag_charge [Nonempty V] (hE : C.deficiency ≤ 1/37600) (x : V)
    (hx : ¬ C.IsGood x) (i : Fin 5)
    (hi : ∀ j : Fin 5, ∀ c : Bool, C.tagged x j c=true ↔ j≠i ∧ c=Pentagon.red i j) :
    1/5+C.wrongToGood x i-C.missingToGood x ≤ (7/10)*C.greedyCharge x := by
  obtain ⟨ha,_,_,hg⟩ := C.small_greedy_bounds hE
  have hd (j : Fin 5) : (1953:ℝ)/10000 ≤ classMass C.label j := by linarith only [(abs_lt.mp (ha j)).1]
  have hi0 : i ∉ taggedClasses (C.tagged x) := by
    simp [taggedClasses,hi]
  have hlow := C.goodLowDegree_le_untagged x i hi0
  have hdegree (j : Fin 5) : C.goodNeighborMass x j (!(Pentagon.red i j)) ≤ 65/10000 := by
    apply le_of_not_gt
    intro h
    have htag : C.tagged x j (!(Pentagon.red i j))=true := decide_eq_true h.le
    have hcolor := ((hi j _).mp htag).2
    cases he : Pentagon.red i j <;> simp [he] at hcolor
  have hsum :
      (∑ j ∈ univ.erase i, C.goodNeighborMass x j (!(Pentagon.red i j))) ≤ 4*(65/10000) := by
    calc
      _ ≤ ∑ j ∈ univ.erase i, ((65:ℝ)/10000) := sum_le_sum fun j _ => hdegree j
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
        norm_num
  have hwrong := C.four_tag_low_wrong_bound x i
  have hcharge := C.greedyCharge_ge_of_bad x hx hd
  linarith only [hsum,hwrong,hlow,(hg i).1,hcharge]

/-- The two exhaustive attachment-label cases give an actual assignment
pointwise for every nongood vertex. -/
theorem local_charge_assignment [Nonempty V] (hE : C.deficiency ≤ 1/37600) (x : V)
    (hx : ¬ C.IsGood x) :
    ∃ i, 1/5+C.wrongToGood x i-C.missingToGood x ≤ (7/10)*C.greedyCharge x := by
  rcases classify_tags (C.tagged x) (C.no_conflicting_tags hE x) with h|⟨i,h⟩
  · exact C.few_tag_charge hE x hx h
  · exact ⟨i,C.four_tag_charge hE x hx i h⟩

#print axioms local_charge_assignment




end FiniteCover.FiveClasses

/-- A monochromatic-triangle-free partial coloring of density at least
four fifths minus the variance allowance forces a near-pentagon
partition of its complete coloring. Wrong edges are unordered. -/
theorem partial_stability [Nonempty V] (adj color : V → V → Bool)
    (hAdj : ∀ u v, adj u v = adj v u) (hDiag : ∀ v, adj v v = false)
    (hColor : ∀ u v, color u v = color v u) (hMono : NoMonochromaticTriangle adj color)
    (hDensity : pairAverage (miss adj) ≤ 1/5+1/37600) :
    ∃ lab : V → Fin 5, (∀ i, |classMass lab i-1/5| < 53/10000) ∧
      pairAverage (fun u v => flag (lab u≠lab v ∧ color u v≠Pentagon.red (lab u) (lab v)))/2 <
        505/10000000 := by
  let G := partialCover adj color hAdj hColor hMono
  obtain ⟨C⟩ : Nonempty G.FiveClasses :=
    partial_fiveClasses adj color hAdj hDiag hColor hMono hDensity
  have hlo : G.low = adj := partialCover_low adj color hAdj hDiag hColor hMono
  have hE : C.deficiency ≤ 1/37600 := by
    unfold FiniteCover.FiveClasses.deficiency
    rw [hlo]
    linarith only [hDensity]
  exact C.exists_partition_of_greedy_charges hE (C.local_charge_assignment hE)

#print axioms partial_stability

end Jacobson.EffectiveSupport


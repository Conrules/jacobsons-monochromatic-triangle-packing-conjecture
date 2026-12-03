import Jacobson.EffectiveSupportFiniteRootBudget

namespace Jacobson.FiniteModel.PentagonRoots

open Finset FlagSampling
open scoped BigOperators

variable {V : Type} [Fintype V] {M : FiniteModel V}

def otherNeighbor (i j : Fin 5) : Fin 5 :=
  if j=i+1 then i+4 else if j=i+4 then i+1 else if j=i+2 then i+3 else i+2

private theorem otherNeighbor_props :
    ∀ i j, i ≠ j → otherNeighbor i j ≠ i ∧ otherNeighbor i j ≠ j ∧
      Pentagon.red i (otherNeighbor i j) = Pentagon.red i j := by decide

private def orientPair (edge : Fin 5 → Fin 5 × Fin 5) (p : Fin 5 × Bool) : Fin 5 × Fin 5 :=
  if p.2 then (edge p.1).swap else edge p.1

private theorem swapped_edge_injective :
    ∀ j (a b : Fin 5 × Bool), a.1 ≠ j → b.1 ≠ j →
      orientPair (fun i => (i,otherNeighbor i j)) a =
      orientPair (fun i => (i,otherNeighbor i j)) b → a=b := by decide

private theorem star_edge_injective :
    ∀ j (a b : Fin 5 × Bool), a.1 ≠ j → b.1 ≠ j →
      orientPair (fun i => (i,j)) a = orientPair (fun i => (i,j)) b → a=b := by decide

/-- A family of distinct unordered root edges can be charged to the
total root weight. The proof includes both orientations of each pair. -/
private theorem rootEdge_sum_le_of_orientations (r : PentagonRoots M)
    (s : Finset (Fin 5)) (edge : Fin 5 → Fin 5 × Fin 5)
    (hinj : ∀ a b : Fin 5 × Bool, a.1 ∈ s → b.1 ∈ s → orientPair edge a = orientPair edge b → a=b) :
    (∑ i ∈ s, r.rootEdgeWeight (edge i).1 (edge i).2) ≤ r.weightSum := by
  let D := s ×ˢ (Finset.univ : Finset Bool)
  let F (p : Fin 5 × Fin 5) := r.rootEdgeWeight p.1 p.2
  have hi : Set.InjOn (orientPair edge) (↑D : Set (Fin 5 × Bool)) := by
    intro a ha b hb h
    exact hinj a b (Finset.mem_product.1 ha).1 (Finset.mem_product.1 hb).1 h
  have hWeight := Finset.sum_le_sum_of_subset_of_nonneg
    (subset_univ (D.image (orientPair edge))) (f := F)
    (fun p _ _ => r.rootEdgeWeight_nonneg p.1 p.2)
  rw [Finset.sum_image hi] at hWeight
  change (∑ p ∈ s ×ˢ (Finset.univ : Finset Bool), F (orientPair edge p)) ≤ ∑ p, F p at hWeight
  rw [Finset.sum_product] at hWeight
  have he (i : Fin 5) : (∑ b : Bool, F (orientPair edge (i,b))) = 2*F (edge i) := by
    rw [Fintype.sum_bool]
    simp only [orientPair,F,Bool.false_eq_true,if_false,if_true]
    change r.rootEdgeWeight (edge i).2 (edge i).1+r.rootEdgeWeight (edge i).1 (edge i).2 = _
    rw [r.rootEdgeWeight_symm (edge i).2 (edge i).1]
    ring
  simp only [he,← Finset.mul_sum] at hWeight
  rw [r.weightSum_eq_pair_sum]
  linarith only [hWeight]

theorem rootRest_le_weightSum (r : PentagonRoots M) (j : Fin 5) :
    r.attachmentRest (r.vertex j) j ≤ r.weightSum := by
  have h := r.rootEdge_sum_le_of_orientations (Finset.univ.erase j) (fun i => (i,j))
    (fun a b ha hb => star_edge_injective j a b (Finset.mem_erase.1 ha).1 (Finset.mem_erase.1 hb).1)
  have he (i : Fin 5) : (if i=j then 0 else M.weight (r.vertex j) (r.vertex i)) =
      if i ∈ (Finset.univ : Finset (Fin 5)).erase j then r.rootEdgeWeight i j else 0 := by
    by_cases hij : i=j
    · simp [hij]
    · simp [hij,rootEdgeWeight,M.weight_symm (r.vertex j) (r.vertex i)]
  unfold attachmentRest
  simp_rw [he]
  rw [← Finset.sum_filter]
  simpa only [Finset.filter_mem_eq_inter,Finset.univ_inter] using h

theorem otherNeighbor_weight_sum (r : PentagonRoots M) (j : Fin 5) :
    (∑ i ∈ Finset.univ.erase j, r.rootEdgeWeight i (otherNeighbor i j)) ≤ r.weightSum :=
  r.rootEdge_sum_le_of_orientations (Finset.univ.erase j) (fun i => (i,otherNeighbor i j))
    (fun a b ha hb => swapped_edge_injective j a b (Finset.mem_erase.1 ha).1 (Finset.mem_erase.1 hb).1)

private theorem otherNeighbor_is_partner (r : PentagonRoots M) (x : V) {i j : Fin 5}
    (hc : Pentagon.Clone (r.attachment x) i) (hp : Pentagon.Partner (r.attachment x) i j) :
    Pentagon.Partner (r.attachment x) i (otherNeighbor i j) := by
  obtain ⟨hi,hj,hcolor⟩ := otherNeighbor_props i j hp.1
  exact ⟨hi.symm,hp.2.2.trans (hcolor.symm.trans (hc _ hi).symm),hp.2.2.trans hcolor.symm⟩

private theorem attachment_three_le (r : PentagonRoots M) (x : V) {i j k : Fin 5}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    M.weight x (r.vertex i)+M.weight x (r.vertex j)+M.weight x (r.vertex k) ≤
      r.attachmentTotal x := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (subset_univ ({i,j,k} : Finset (Fin 5))) (f := fun a => M.weight x (r.vertex a))
    (fun a _ _ => M.weight_nonneg x (r.vertex a))
  simpa [Finset.sum_insert,hij,hik,hjk,add_assoc,attachmentTotal] using h

private theorem attachment_column_pointwise {r : PentagonRoots M} {κ d : ℝ} (hm : r.NearMinimum κ)
    (hdegree : ∀ x, 0 < M.vertexMass x → |M.centeredTotalRowFee x| ≤ d)
    (x : V) (hx : 0 < M.vertexMass x) {i j : Fin 5}
    (hc : Pentagon.Clone (r.attachment x) i) (hij : i ≠ j) :
    M.weight x (r.vertex j) ≤ r.rootEdgeWeight i (otherNeighbor i j)+2*r.attachmentResidual κ x i+10*d := by
  have hd : 0 ≤ d := (abs_nonneg _).trans (hdegree x hx)
  by_cases hp : Pentagon.Partner (r.attachment x) i j
  · let k := otherNeighbor i j
    obtain ⟨hki,hkj,_⟩ := otherNeighbor_props i j hij
    have hCover := r.attachment_partner_cover x (r.otherNeighbor_is_partner x hc hp)
    have hSum := r.attachment_three_le x hij hki.symm hkj.symm
    have hLow := (abs_le.mp (hdegree x hx)).1
    have hHigh := (abs_le.mp (hdegree (r.vertex i) (r.positive i))).2
    have hE := residual_nonneg hm x hx hc
    have hκ := hm.tolerance_nonneg
    have ht : r.attachmentTotal x-1 ≤ r.attachmentResidual κ x i+10*d := by
      unfold attachmentResidual
      linarith only [hLow,hHigh,hκ]
    linarith only [hCover,hSum,ht,hE]
  · have h := nonpartner_attachment_le_twice_residual hm x hx hc hij.symm hp
    linarith only [h,r.rootEdgeWeight_nonneg i (otherNeighbor i j),hd]

noncomputable def columnWeight (r : PentagonRoots M) (i j : Fin 5) : ℝ :=
  ∑ x, r.classWeight i x*M.weight x (r.vertex j)

theorem columnWeight_nonneg (r : PentagonRoots M) (i j : Fin 5) : 0 ≤ r.columnWeight i j :=
  Finset.sum_nonneg fun x _ => mul_nonneg (r.classWeight_nonneg i x) (M.weight_nonneg x (r.vertex j))

theorem columnWeight_le_mass (r : PentagonRoots M) (i j : Fin 5) :
    r.columnWeight i j ≤ r.classMass i := by
  apply Finset.sum_le_sum
  intro x _
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (M.weight_le_one x (r.vertex j)) (r.classWeight_nonneg i x)

theorem columnWeight_le_otherNeighbor {r : PentagonRoots M} {κ d : ℝ}
    (hm : r.NearMinimum κ)
    (hdegree : ∀ x, 0 < M.vertexMass x → |M.centeredTotalRowFee x| ≤ d) {i j : Fin 5} (hij : i ≠ j) :
    r.columnWeight i j ≤
      r.classMass i*r.rootEdgeWeight i (otherNeighbor i j)+2*r.classResidual κ i+10*d*r.classMass i := by
  have h := r.class_weighted_upper i (fun x => M.weight x (r.vertex j))
    (fun x => r.rootEdgeWeight i (otherNeighbor i j)+2*r.attachmentResidual κ x i+10*d)
    (fun x hx hc => attachment_column_pointwise hm hdegree x hx hc hij)
  change r.columnWeight i j ≤ _ at h
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,
    show ∀ a b : ℝ, a*(2*b) = 2*(a*b) by intros; ring,← Finset.mul_sum] at h
  unfold classMass classResidual
  linarith only [h]

private theorem classMass_le_of_minimum (r : PentagonRoots M) {m : ℝ}
    (hm : ∀ i, m ≤ r.classMass i) (j : Fin 5) :
    r.classMass j ≤ 1-4*m := by
  have hl := Finset.sum_le_sum (s := Finset.univ.erase j) (fun i _ => hm i)
  simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
  norm_num at hl
  rw [r.classMass_sum] at hl
  linarith only [hl,r.badMass_nonneg]

/-- The column estimate uses the distinct partner edges in one five-cycle
template. It remains valid when one or more clone classes have zero mass. -/
theorem column_estimate {r : PentagonRoots M} {κ d m : ℝ}
    (hm : r.NearMinimum κ)
    (hdegree : ∀ x, 0 < M.vertexMass x → |M.centeredTotalRowFee x| ≤ d)
    (hd : 0 ≤ d) (hclass : ∀ i, m ≤ r.classMass i) (j : Fin 5) :
    M.totalRowFee (r.vertex j) ≤ r.classMass j+(1-4*m)*r.weightSum+r.badMass+
      2*r.residualMass κ+10*d := by
  let s := Finset.univ.erase j
  let a := r.classMass
  let B := r.badMass
  have hP := r.mean_partition (fun x => M.weight x (r.vertex j))
  have hP' : (∑ i, r.columnWeight i j)+(∑ x, r.badWeight x*M.weight x (r.vertex j)) =
      M.totalRowFee (r.vertex j) := by
    rw [M.totalRowFee_eq_expect_weight]
    rw [show M.weight (r.vertex j) = fun x => M.weight x (r.vertex j) from
      funext fun x => M.weight_symm _ _]
    exact hP
  have hbad : (∑ x, r.badWeight x*M.weight x (r.vertex j)) ≤ B := by
    change (∑ x, r.badWeight x*M.weight x (r.vertex j)) ≤ ∑ x, r.badWeight x
    apply Finset.sum_le_sum
    intro x _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (M.weight_le_one x (r.vertex j)) (r.badWeight_nonneg x)
  have hmass : 0 ≤ 1-4*m := (r.classMass_nonneg j).trans (r.classMass_le_of_minimum hclass j)
  have hA : (∑ i ∈ s, a i) ≤ 1 := by
    have he := Finset.sum_erase_add Finset.univ a (Finset.mem_univ j)
    change (∑ i ∈ s, a i)+a j = ∑ i, a i at he
    have hs : ∑ i, a i = 1-B := r.classMass_sum
    linarith only [he,hs,r.classMass_nonneg j,r.badMass_nonneg]
  have hQ : (∑ i ∈ s, r.classResidual κ i) ≤ r.residualMass κ :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => classResidual_nonneg hm i)
  have hW : (∑ i ∈ s, a i*r.rootEdgeWeight i (otherNeighbor i j)) ≤ (1-4*m)*r.weightSum := by
    calc
      _ ≤ ∑ i ∈ s, (1-4*m)*r.rootEdgeWeight i (otherNeighbor i j) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (r.classMass_le_of_minimum hclass i)
          (r.rootEdgeWeight_nonneg i (otherNeighbor i j))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (r.otherNeighbor_weight_sum j) hmass
  have hcol := Finset.sum_le_sum (s := s) fun i hi =>
    columnWeight_le_otherNeighbor hm hdegree (Finset.mem_erase.1 hi).1
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hcol
  have hE := Finset.sum_erase_add Finset.univ (fun i => r.columnWeight i j) (Finset.mem_univ j)
  change (∑ i ∈ s, r.columnWeight i j)+r.columnWeight j j = ∑ i, r.columnWeight i j at hE
  have hdiag := r.columnWeight_le_mass j j
  have hAr := mul_le_mul_of_nonneg_left hA (show 0 ≤ 10*d by positivity)
  change M.totalRowFee (r.vertex j) ≤ a j+(1-4*m)*r.weightSum+B+2*r.residualMass κ+10*d
  nlinarith only [hP',hbad,hcol,hW,hQ,hE,hdiag,hAr]

theorem column_estimate_for_bootstrap {r : PentagonRoots M}
    (hm : r.NearMinimum Pentagon.rootTolerance)
    (hdegree : ∀ x, 0 < M.vertexMass x → |M.centeredTotalRowFee x| ≤ Pentagon.defectScale)
    (hroot : ∀ j, 1/5-Pentagon.costGap-Pentagon.defectScale ≤ M.totalRowFee (r.vertex j))
    (hW : r.weightSum ≤ Pentagon.rootWeightBound) {m : ℝ} (hclass : ∀ i, m ≤ r.classMass i) (j : Fin 5) :
    1/5-Pentagon.costGap-Pentagon.defectScale ≤
      r.classMass j+(1-4*m)*Pentagon.rootWeightBound+r.badMass+
      2*r.residualMass Pentagon.rootTolerance+10*Pentagon.defectScale := by
  have h := column_estimate hm hdegree (by norm_num [Pentagon.defectScale]) hclass j
  have hpos : 0 ≤ 1-4*m := (r.classMass_nonneg j).trans (r.classMass_le_of_minimum hclass j)
  have hw := mul_le_mul_of_nonneg_left hW hpos
  linarith only [h,hroot j,hw]

#print axioms rootRest_le_weightSum
#print axioms column_estimate
#print axioms column_estimate_for_bootstrap

end Jacobson.FiniteModel.PentagonRoots

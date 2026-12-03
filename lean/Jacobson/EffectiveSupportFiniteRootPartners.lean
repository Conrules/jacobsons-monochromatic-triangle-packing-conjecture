import Jacobson.EffectiveSupportFiniteRoots
import Jacobson.PentagonWeights

namespace Jacobson.FiniteModel.PentagonRoots

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] {M : FiniteModel V}

noncomputable def rootEdgeWeight (r : PentagonRoots M) (i j : Fin 5) : ℝ :=
  if i=j then 0 else M.weight (r.vertex i) (r.vertex j)

theorem rootEdgeWeight_symm (r : PentagonRoots M) (i j : Fin 5) :
    r.rootEdgeWeight i j = r.rootEdgeWeight j i := by
  simp only [rootEdgeWeight,M.weight_symm (r.vertex j) (r.vertex i),eq_comm (a := j)]

theorem rootEdgeWeight_nonneg (r : PentagonRoots M) (i j : Fin 5) :
    0 ≤ r.rootEdgeWeight i j := by
  unfold rootEdgeWeight
  split <;> first | exact le_rfl | exact M.weight_nonneg _ _

theorem weightSum_eq_pair_sum (r : PentagonRoots M) :
    r.weightSum = (∑ p : Fin 5 × Fin 5, r.rootEdgeWeight p.1 p.2)/2 := by
  rw [Fintype.sum_prod_type]
  rfl

theorem weightSum_nonneg (r : PentagonRoots M) : 0 ≤ r.weightSum := by
  rw [r.weightSum_eq_pair_sum]
  exact div_nonneg (Finset.sum_nonneg fun p _ => r.rootEdgeWeight_nonneg p.1 p.2) (by norm_num)

theorem two_root_weights_le (r : PentagonRoots M) {a b c d : Fin 5} (hab : a ≠ b) (hcd : c ≠ d)
    (hforward : (a,b) ≠ (c,d)) (hbackward : (a,b) ≠ (d,c)) :
    r.rootEdgeWeight a b+r.rootEdgeWeight c d ≤ r.weightSum := by
  let f (p : Fin 5 × Fin 5) := r.rootEdgeWeight p.1 p.2
  have h₁ : (a,b) ≠ (b,a) := fun h => hab (congrArg Prod.fst h)
  have h₂ : (b,a) ≠ (c,d) := fun h => hbackward (congrArg Prod.swap h)
  have h₃ : (b,a) ≠ (d,c) := fun h => hforward (congrArg Prod.swap h)
  have h₄ : (c,d) ≠ (d,c) := fun h => hcd (congrArg Prod.fst h)
  have hA : (a,b) ∉ ({(b,a),(c,d),(d,c)} : Finset (Fin 5 × Fin 5)) := by
    simp only [mem_insert, mem_singleton]
    exact fun h => h.elim h₁ (fun h => h.elim hforward hbackward)
  have hB : (b,a) ∉ ({(c,d),(d,c)} : Finset (Fin 5 × Fin 5)) := by
    simp only [mem_insert,mem_singleton]
    exact fun h => h.elim h₂ h₃
  have hC : (c,d) ∉ ({(d,c)} : Finset (Fin 5 × Fin 5)) := by simpa only [mem_singleton] using h₄
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (show ({(a,b),(b,a),(c,d),(d,c)} : Finset (Fin 5 × Fin 5)) ⊆ Finset.univ from subset_univ _)
    (fun p _ _ => r.rootEdgeWeight_nonneg p.1 p.2)
  simp only [sum_insert hA,sum_insert hB,sum_insert hC,sum_singleton] at h
  change r.rootEdgeWeight a b+(r.rootEdgeWeight b a+(r.rootEdgeWeight c d+r.rootEdgeWeight d c)) ≤
    ∑ p : Fin 5 × Fin 5, f p at h
  rw [r.rootEdgeWeight_symm b a,r.rootEdgeWeight_symm d c] at h
  rw [r.weightSum_eq_pair_sum]
  linarith only [h]

theorem root_weight_le (r : PentagonRoots M) (i j : Fin 5) :
    r.rootEdgeWeight i j ≤ r.weightSum := by
  by_cases h : i=j
  · subst j
    simpa only [rootEdgeWeight,if_true] using r.weightSum_nonneg
  obtain ⟨k,_,_,hki,hkj,_,_,_,_⟩ := Pentagon.distinct_rows_differ_twice i j h
  have he := r.two_root_weights_le (a := i) (b := j) (c := i) (d := k) h hki.symm
    (fun e => hkj (congrArg Prod.snd e).symm)
    (fun e => hki (congrArg Prod.fst e).symm)
  linarith only [he,r.rootEdgeWeight_nonneg i k]

private theorem asBool_injective : Function.Injective FiniteModel.asBool := by
  intro a b h
  cases a <;> cases b <;> simp_all [FiniteModel.asBool]

noncomputable def attachmentTotal (r : PentagonRoots M) (x : V) : ℝ :=
  ∑ i, M.weight x (r.vertex i)

theorem attachmentTotal_eq_self_add_rest (r : PentagonRoots M) (x : V) (i : Fin 5) :
    r.attachmentTotal x = M.weight x (r.vertex i)+r.attachmentRest x i := by
  unfold attachmentRest attachmentTotal
  have h (j : Fin 5) : M.weight x (r.vertex j) =
      (if j=i then M.weight x (r.vertex i) else 0)+(if j=i then 0 else M.weight x (r.vertex j)) := by
    by_cases hj : j=i <;> simp [hj]
  conv_lhs => rw [show (∑ j, M.weight x (r.vertex j)) =
      ∑ j, ((if j=i then M.weight x (r.vertex i) else 0)+(if j=i then 0 else M.weight x (r.vertex j)))
    from Finset.sum_congr rfl (fun j _ => h j)]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem attachment_partner_cover (r : PentagonRoots M) (x : V) {i j : Fin 5}
    (hp : Pentagon.Partner (r.attachment x) i j) :
    1 ≤ M.weight x (r.vertex i)+M.weight x (r.vertex j)+r.rootEdgeWeight i j := by
  have hc₁ : M.color x (r.vertex i) = M.color x (r.vertex j) := asBool_injective hp.2.1
  have hc₂ : M.color x (r.vertex i) = M.color (r.vertex i) (r.vertex j) :=
    asBool_injective (hp.2.2.trans (r.template hp.1).symm)
  simpa only [rootEdgeWeight,hp.1,if_false] using M.covers x (r.vertex i) (r.vertex j) hc₁ hc₂

theorem bad_attachment_lower (r : PentagonRoots M) (x : V)
    (hbad : ∀ i, ¬ Pentagon.Clone (r.attachment x) i) : 2-r.weightSum ≤ r.attachmentTotal x := by
  apply Pentagon.bad_attachment_weight (r.attachment x) (fun i => M.weight x (r.vertex i))
    r.rootEdgeWeight r.weightSum (fun _ => M.weight_nonneg _ _)
    (fun _ _ => r.attachment_partner_cover x) _ hbad
  intro a b c d hab hac had hbc hbd hcd
  exact r.two_root_weights_le hab hcd (fun e => hac (congrArg Prod.fst e))
    (fun e => had (congrArg Prod.fst e))

/-- A correction tolerance can be the original root tolerance or the
exact excess of the first replacement. -/
noncomputable def attachmentResidual (r : PentagonRoots M) (κ : ℝ) (x : V) (i : Fin 5) : ℝ :=
  r.attachmentTotal x-1+
    5*(M.centeredTotalRowFee x-M.centeredTotalRowFee (r.vertex i))+κ/2

theorem attachmentRest_ge_sum {J : Finset (Fin 5)} (r : PentagonRoots M) (x : V) (i : Fin 5)
    (hJ : i ∉ J) : ∑ j ∈ J, M.weight x (r.vertex j) ≤ r.attachmentRest x i := by
  have hpoint (j : Fin 5) (hj : j ∈ J) :
      M.weight x (r.vertex j) = (if j=i then 0 else M.weight x (r.vertex j)) := by
    have hne : j ≠ i := fun he => hJ (he ▸ hj)
    simp only [hne,if_false]
  rw [Finset.sum_congr rfl hpoint]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun j _ _ => by split <;> first | exact le_rfl | exact M.weight_nonneg _ _)

theorem defect_le_twice_residual (r : PentagonRoots M) (x : V) {i : Fin 5}
    (hc : Pentagon.Clone (r.attachment x) i) (κ : ℝ) :
    r.replacementDefect x i+κ ≤ 2*r.attachmentResidual κ x i := by
  obtain ⟨a,b,hab,hai,hbi,hpa,hpb⟩ := Pentagon.clone_has_two_partners _ i hc
  have hA := r.attachment_partner_cover x hpa
  have hB := r.attachment_partner_cover x hpb
  have hNonSelf := r.attachmentRest_ge_sum x i (J := {a,b}) (by simp [hai.symm,hbi.symm])
  have hRoot := r.attachmentRest_ge_sum (r.vertex i) i (J := {a,b}) (by simp [hai.symm,hbi.symm])
  simp only [Finset.sum_insert,Finset.mem_singleton,hab,not_false_eq_true,Finset.sum_singleton] at hNonSelf hRoot
  simp only [rootEdgeWeight,hai.symm,hbi.symm,if_false] at hA hB
  have he := r.attachmentTotal_eq_self_add_rest x i
  unfold replacementDefect attachmentResidual FiniteModel.centeredTotalRowFee
  linarith only [hA,hB,hNonSelf,hRoot,he]

theorem residual_nonneg {r : PentagonRoots M} {κ : ℝ} (hm : r.NearMinimum κ)
    (x : V) (hx : 0 < M.vertexMass x) {i : Fin 5} (hc : Pentagon.Clone (r.attachment x) i) :
    0 ≤ r.attachmentResidual κ x i := by
  have h := r.defect_le_twice_residual x hc κ
  linarith only [h,replacementDefect_add_nonneg hm i x hx hc]

theorem nonpartner_attachment_le_twice_residual {r : PentagonRoots M} {κ : ℝ}
    (hm : r.NearMinimum κ) (x : V) (hx : 0 < M.vertexMass x) {i j : Fin 5}
    (hc : Pentagon.Clone (r.attachment x) i) (hji : j ≠ i)
    (hn : ¬ Pentagon.Partner (r.attachment x) i j) :
    M.weight x (r.vertex j) ≤ 2*r.attachmentResidual κ x i := by
  obtain ⟨a,b,hab,hai,hbi,hpa,hpb⟩ := Pentagon.clone_has_two_partners _ i hc
  have hja : j ≠ a := fun h => hn (h ▸ hpa)
  have hjb : j ≠ b := fun h => hn (h ▸ hpb)
  have hA := r.attachment_partner_cover x hpa
  have hB := r.attachment_partner_cover x hpb
  have hNonSelf := r.attachmentRest_ge_sum x i (J := {j,a,b}) (by simp [hji.symm,hai.symm,hbi.symm])
  have hRoot := r.attachmentRest_ge_sum (r.vertex i) i (J := {a,b}) (by simp [hai.symm,hbi.symm])
  have hmem : j ∉ ({a,b} : Finset (Fin 5)) := by simp [hja,hjb]
  simp only [Finset.sum_insert hmem,Finset.sum_insert,Finset.mem_singleton,hab,not_false_eq_true,
    Finset.sum_singleton] at hNonSelf hRoot
  simp only [rootEdgeWeight,hai.symm,hbi.symm,if_false] at hA hB
  have he := r.attachmentTotal_eq_self_add_rest x i
  have hv := replacementDefect_add_nonneg hm i x hx hc
  unfold replacementDefect at hv
  unfold attachmentResidual FiniteModel.centeredTotalRowFee
  linarith only [hA,hB,hNonSelf,hRoot,he,hv]

#print axioms attachment_partner_cover
#print axioms bad_attachment_lower
#print axioms defect_le_twice_residual
#print axioms nonpartner_attachment_le_twice_residual

end Jacobson.FiniteModel.PentagonRoots

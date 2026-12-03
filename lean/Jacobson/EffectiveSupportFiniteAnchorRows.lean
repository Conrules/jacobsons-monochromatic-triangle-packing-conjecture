import Jacobson.EffectiveSupportFiniteRootBudget
import Jacobson.PentagonAnchorRows
import Jacobson.PentagonConflict

namespace Jacobson.FiniteModel.PentagonRoots

open Finset FlagSampling
open scoped BigOperators

variable {V : Type} [Fintype V] {M : FiniteModel V}

private def EncodesEdge (e : Pentagon.ConflictVertex) (i j : Fin 5) : Prop :=
  Pentagon.conflictEndpoints e = (i,j) ∨ Pentagon.conflictEndpoints e = (j,i)

private instance (e : Pentagon.ConflictVertex) (i j : Fin 5) : Decidable (EncodesEdge e i j) := by
  unfold EncodesEdge
  infer_instance

private theorem encoded_edge_color :
    ∀ e i j, EncodesEdge e i j → e.2 = Pentagon.red i j := by decide

private def encodeOrientation (p : Pentagon.ConflictVertex × Bool) : Fin 5 × Fin 5 :=
  if p.2 then (Pentagon.conflictEndpoints p.1).swap else Pentagon.conflictEndpoints p.1

private theorem encodeOrientation_injective : Function.Injective encodeOrientation := by decide

private theorem image_encodeOrientation :
    (Finset.univ.image encodeOrientation : Finset (Fin 5 × Fin 5)) =
      Finset.univ.filter (fun a : Fin 5 × Fin 5 => a.1 ≠ a.2) := by
  ext x
  rw [Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨⟨e,b⟩,_,rfl⟩
    refine ⟨Finset.mem_univ _,?_⟩
    cases b
    · exact Pentagon.endpoints_distinct e
    · exact (Pentagon.endpoints_distinct e).symm
  · rintro ⟨_,hne⟩
    obtain ⟨e,he | he⟩ := Pentagon.all_pentagon_edges x.1 x.2 hne
    · refine ⟨(e,false),Finset.mem_univ _,?_⟩
      simpa only [encodeOrientation,Bool.false_eq_true,if_false,Prod.eta] using he
    · refine ⟨(e,true),Finset.mem_univ _,?_⟩
      simp only [encodeOrientation,if_true,he,Prod.swap_prod_mk,Prod.eta]

private noncomputable def conflictEdgeWeight (r : PentagonRoots M) (e : Pentagon.ConflictVertex) : ℝ :=
  r.rootEdgeWeight (Pentagon.conflictEndpoints e).1 (Pentagon.conflictEndpoints e).2

private theorem sum_conflictEdgeWeight (r : PentagonRoots M) :
    (∑ e, r.conflictEdgeWeight e) = r.weightSum := by
  let f (p : Fin 5 × Fin 5) := r.rootEdgeWeight p.1 p.2
  have hsum : (∑ p : Pentagon.ConflictVertex × Bool, f (encodeOrientation p)) =
      ∑ p : Fin 5 × Fin 5, f p := by
    rw [← Finset.sum_image encodeOrientation_injective.injOn, image_encodeOrientation,Finset.sum_filter]
    apply Finset.sum_congr rfl
    rintro ⟨a,b⟩ _
    by_cases h : a=b
    · subst b
      simp [f,rootEdgeWeight]
    · simp [h]
  rw [Fintype.sum_prod_type] at hsum
  have he (e : Pentagon.ConflictVertex) : (∑ b : Bool, f (encodeOrientation (e,b))) =
      2*r.conflictEdgeWeight e := by
    rw [Fintype.sum_bool]
    change r.rootEdgeWeight (Pentagon.conflictEndpoints e).2 (Pentagon.conflictEndpoints e).1+
      r.rootEdgeWeight (Pentagon.conflictEndpoints e).1 (Pentagon.conflictEndpoints e).2 = _
    rw [r.rootEdgeWeight_symm (Pentagon.conflictEndpoints e).2 (Pentagon.conflictEndpoints e).1]
    unfold conflictEdgeWeight
    ring
  simp only [he,← Finset.mul_sum] at hsum
  rw [r.weightSum_eq_pair_sum]
  linarith only [hsum]

noncomputable def conflictWeight (r : PentagonRoots M) : ℝ :=
  (∑ e, ∑ f, if Pentagon.Conflicts e f then r.conflictEdgeWeight e*r.conflictEdgeWeight f else 0)/2

private theorem conflictWeight_nonneg (r : PentagonRoots M) : 0 ≤ r.conflictWeight := by
  unfold conflictWeight
  apply div_nonneg _ (by norm_num)
  exact Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun f _ => by
    split
    · exact mul_nonneg (r.rootEdgeWeight_nonneg _ _) (r.rootEdgeWeight_nonneg _ _)
    · exact le_rfl

private theorem weight_of_encoding (r : PentagonRoots M) {e : Pentagon.ConflictVertex} {i j : Fin 5}
    (h : EncodesEdge e i j) : r.conflictEdgeWeight e = r.rootEdgeWeight i j := by
  rcases h with h | h
  · simp only [conflictEdgeWeight,h]
  · simp only [conflictEdgeWeight,h,r.rootEdgeWeight_symm j i]

private theorem compatible_root_pair_bound (r : PentagonRoots M) {a b c d : Fin 5}
    (hab : a ≠ b) (hcd : c ≠ d) (hpair : (a,b) ≠ (c,d)) (hpair' : (a,b) ≠ (d,c))
    (hcompat : Pentagon.red a b = Pentagon.red c d ∨ (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)) :
    r.rootEdgeWeight a b+r.rootEdgeWeight c d ≤ r.weightSum-(2/5)*r.conflictWeight := by
  obtain ⟨e,he⟩ := Pentagon.all_pentagon_edges a b hab
  obtain ⟨f,hf⟩ := Pentagon.all_pentagon_edges c d hcd
  have he' : EncodesEdge e a b := he
  have hf' : EncodesEdge f c d := hf
  have hne : e ≠ f := by
    intro h
    subst f
    rcases he with he | he <;> rcases hf with hf | hf
    · exact hpair (he.symm.trans hf)
    · exact hpair' (he.symm.trans hf)
    · exact hpair' (congrArg Prod.swap (he.symm.trans hf))
    · exact hpair (congrArg Prod.swap (he.symm.trans hf))
  have hallow : ¬ Pentagon.Conflicts e f := by
    rw [Pentagon.pentagon_conflict_graph]
    intro h
    rcases hcompat with hsame | ⟨hac,had,hbc,hbd⟩
    · exact h.1 ((encoded_edge_color e a b he').trans (hsame.trans (encoded_edge_color f c d hf').symm))
    · rcases he with he | he <;> rcases hf with hf | hf <;>
        simp [Pentagon.sharesEndpoint,he,hf,hac,had,hbc,hbd] at h
  have hbox (g : Pentagon.ConflictVertex) : r.conflictEdgeWeight g ≤ 1 := by
    unfold conflictEdgeWeight rootEdgeWeight
    split <;> first | exact zero_le_one | exact M.weight_le_one _ _
  have h := Pentagon.allowed_pair_weight_bound r.conflictEdgeWeight e f hne hallow
    (fun _ => r.rootEdgeWeight_nonneg _ _) hbox
  rw [r.weight_of_encoding he',r.weight_of_encoding hf',r.sum_conflictEdgeWeight] at h
  unfold conflictWeight
  linarith only [h]

noncomputable def meanAttachment (r : PentagonRoots M) : ℝ :=
  expect M.vertexMass r.attachmentTotal

noncomputable def meanGoodRest (r : PentagonRoots M) : ℝ :=
  ∑ i, ∑ x, r.classWeight i x*r.attachmentRest x i

theorem meanGoodRest_nonneg (r : PentagonRoots M) : 0 ≤ r.meanGoodRest :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ => mul_nonneg (r.classWeight_nonneg i x)
    (Finset.sum_nonneg fun j _ => by split <;>
      first | exact le_rfl | exact M.weight_nonneg _ _)

private theorem meanAttachment_nonneg (r : PentagonRoots M) : 0 ≤ r.meanAttachment :=
  expect_nonneg M.vertexMass_nonneg (fun _ => Finset.sum_nonneg fun _ _ => M.weight_nonneg _ _)

private theorem attachment_partner_mean_bound (r : PentagonRoots M) (Q : ℝ)
    (hBad : ∀ x, (∀ i, ¬ Pentagon.Clone (r.attachment x) i) → 2-Q ≤ r.attachmentTotal x)
    (hGood : ∀ x i, Pentagon.Clone (r.attachment x) i →
      (1-Q/2)+r.attachmentRest x i/2 ≤ r.attachmentTotal x) :
    (1-Q/2)*(1+r.badMass)+r.meanGoodRest/2 ≤ r.meanAttachment := by
  have hRaw := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) fun i _ =>
    r.class_weighted_upper i (fun x => (1-Q/2)+r.attachmentRest x i/2)
      r.attachmentTotal (fun x _ hi => hGood x i hi)
  have he (i : Fin 5) (x : V) :
      r.classWeight i x*((1-Q/2)+r.attachmentRest x i/2) =
      r.classWeight i x*(1-Q/2)+(r.classWeight i x*r.attachmentRest x i)/2 := by ring
  simp only [he,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_div] at hRaw
  change (∑ i, r.classMass i)*(1-Q/2)+r.meanGoodRest/2 ≤
    ∑ i, ∑ x, r.classWeight i x*r.attachmentTotal x at hRaw
  rw [r.classMass_sum] at hRaw
  have hbad := r.bad_weighted_lower r.attachmentTotal (2-Q) (fun x _ hb => hBad x hb)
  have h := r.mean_partition r.attachmentTotal
  unfold meanAttachment
  nlinarith only [h,hRaw,hbad]

private theorem conflicting_partner_budget (r : PentagonRoots M) :
    (1-(r.weightSum-(2/5)*r.conflictWeight)/2)*(1+r.badMass)+r.meanGoodRest/2 ≤ r.meanAttachment := by
  let Q := r.weightSum-(2/5)*r.conflictWeight
  apply r.attachment_partner_mean_bound Q
  · intro x hx
    apply Pentagon.bad_attachment_weight (r.attachment x) (fun i => M.weight x (r.vertex i))
      r.rootEdgeWeight Q (fun _ => M.weight_nonneg _ _)
      (fun _ _ => r.attachment_partner_cover x) _ hx
    intro a b c d hab hac had hbc hbd hcd
    exact r.compatible_root_pair_bound hab hcd (fun h => hac (congrArg Prod.fst h))
      (fun h => had (congrArg Prod.fst h)) (Or.inr ⟨hac,had,hbc,hbd⟩)
  · intro x i hc
    obtain ⟨a,b,hab,hai,hbi,hpa,hpb⟩ := Pentagon.clone_has_two_partners _ i hc
    have hA := r.attachment_partner_cover x hpa
    have hB := r.attachment_partner_cover x hpb
    have hQ : r.rootEdgeWeight i a+r.rootEdgeWeight i b ≤ Q :=
      r.compatible_root_pair_bound hai.symm hbi.symm (fun h => hab (congrArg Prod.snd h))
        (fun h => hbi (congrArg Prod.fst h).symm) (Or.inl (hpa.2.2.symm.trans hpb.2.2))
    have hR := r.attachmentRest_ge_sum x i (J := {a,b}) (by simp [hai.symm,hbi.symm])
    simp only [Finset.sum_insert,Finset.mem_singleton,hab,not_false_eq_true,Finset.sum_singleton] at hR
    have he := r.attachmentTotal_eq_self_add_rest x i
    linarith only [hA,hB,hQ,hR,he]

/-- The normalized geometric and conflict rows use only the actual
padded attachment averages of this finite model. The quantitative
local-packing input is the first geometry inequality. -/
theorem normalized_geometry_rows (r : PentagonRoots M)
    (hGeometry : 101 ≤ 1200000*r.badMass+634200*r.meanGoodRest) :
    2*(1268400+101)-(1268400+101)*r.weightSum-2*1268400*r.meanAttachment ≤ 0 ∧
    5*(2*(1268400+101)-(1268400+101)*r.weightSum-2*1268400*r.meanAttachment)+
      2*(1268400+101)*r.conflictWeight ≤ 0 := by
  let Q := r.weightSum-(2/5)*r.conflictWeight
  have hQ : 0 ≤ Q := by
    have h := r.compatible_root_pair_bound (a := 0) (b := 1) (c := 1) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
    exact (add_nonneg (r.rootEdgeWeight_nonneg 0 1) (r.rootEdgeWeight_nonneg 1 2)).trans h
  have hQB : Q ≤ r.weightSum := by
    unfold Q
    linarith only [mul_nonneg (by norm_num : (0:ℝ) ≤ 2/5) r.conflictWeight_nonneg]
  have h := r.conflicting_partner_budget
  change (1-Q/2)*(1+r.badMass)+r.meanGoodRest/2 ≤ r.meanAttachment at h
  have hW : (1-r.weightSum/2)*(1+r.badMass)+r.meanGoodRest/2 ≤ r.meanAttachment := by
    have hm := mul_le_mul_of_nonneg_right (show 1-r.weightSum/2 ≤ 1-Q/2 by linarith only [hQB])
      (show 0 ≤ 1+r.badMass by linarith only [r.badMass_nonneg])
    linarith only [h,hm]
  exact ⟨Pentagon.normalized_geometry3_row _ _ _ _ r.meanAttachment_nonneg r.badMass_nonneg
      r.meanGoodRest_nonneg r.weightSum_nonneg hGeometry hW,
    Pentagon.conflict_geometry3_row _ _ _ _ _ _ r.meanAttachment_nonneg r.badMass_nonneg
      r.meanGoodRest_nonneg hQ hGeometry h le_rfl⟩

#print axioms normalized_geometry_rows

end Jacobson.FiniteModel.PentagonRoots

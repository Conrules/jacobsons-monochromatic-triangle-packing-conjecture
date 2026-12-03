import Jacobson.FeeClosure
import Jacobson.ModelPadding
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.UnitInterval

/-! Compact extraction of all finite color/weight moments along one ultrafilter.
Independent disjoint tests still multiply in the resulting limit. -/

namespace Jacobson.MomentLimit

open FlagSampling Finset Filter
open scoped Topology

structure Example where
  V : Type
  finite : Fintype V
  model : @FiniteModel V finite

attribute [instance] Example.finite

structure Atom (I : Type) where
  x : I
  y : I
  color : Option Color  -- none records the edge weight

structure Test where
  coords : Type
  finite : Fintype coords
  equality : DecidableEq coords
  atoms : List (Atom coords)

attribute [instance] Test.finite Test.equality

def Atom.map {I J : Type} (e : I → J) (a : Atom I) : Atom J := ⟨e a.x,e a.y,a.color⟩

noncomputable def Atom.eval {I : Type} (a : Atom I) (S : Example) (v : I → S.V) : ℝ :=
  match a.color with
  | none => S.model.weight (v a.x) (v a.y)
  | some c => S.model.indicator c (v a.x) (v a.y)

private theorem atom_box {I : Type} (a : Atom I) (S : Example) (v : I → S.V) :
    Atom.eval a S v ∈ Set.Icc (0:ℝ) 1 := by
  unfold Atom.eval
  split
  · exact ⟨S.model.weight_nonneg _ _,S.model.weight_le_one _ _⟩
  · unfold FiniteModel.indicator
    split <;> norm_num

noncomputable def obs {I : Type} (atoms : List (Atom I)) (S : Example) (v : I → S.V) : ℝ :=
  (atoms.map (fun a => a.eval S v)).prod

private theorem obs_box {I : Type} (as : List (Atom I)) (S : Example) (v : I → S.V) :
    obs as S v ∈ Set.Icc (0:ℝ) 1 := by
  induction as with
  | nil => norm_num [obs]
  | cons a as ih =>
    have h := atom_box a S v
    change a.eval S v * obs as S v ∈ Set.Icc (0:ℝ) 1
    exact ⟨mul_nonneg h.1 ih.1, (mul_le_mul h.2 ih.2 ih.1 zero_le_one).trans_eq (one_mul _)⟩

noncomputable def sampleMass {I : Type} [Fintype I] (S : Example) (v : I → S.V) : ℝ :=
  ∏ i, S.model.vertexMass (v i)

private theorem mass_total (I : Type) [Fintype I] [DecidableEq I] (S : Example) :
    (∑ v : I → S.V, sampleMass S v) = 1 := by
  classical
  have hp := Finset.prod_univ_sum (ι := I) (t := fun _ => (univ : Finset S.V))
    (fun _ x => S.model.vertexMass x)
  simpa [sampleMass, S.model.vertexMass_total] using hp.symm

noncomputable def density (T : Test) (S : Example) : ℝ :=
  FlagSampling.expect (sampleMass S) (obs T.atoms S)

theorem density_box (T : Test) (S : Example) : density T S ∈ Set.Icc (0:ℝ) 1 := by
  have hm (v : T.coords → S.V) : 0 ≤ sampleMass S v :=
    Finset.prod_nonneg fun i _ => S.model.vertexMass_nonneg _
  refine ⟨FlagSampling.expect_nonneg hm (fun v => (obs_box T.atoms S v).1), ?_⟩
  have h := expect_mono hm (fun v => (obs_box T.atoms S v).2)
  exact h.trans_eq (by simpa only [FlagSampling.expect, mul_one] using mass_total T.coords S)

def disjoint (P Q : Test) : Test :=
  ⟨P.coords ⊕ Q.coords, inferInstance, inferInstance,
    P.atoms.map (Atom.map Sum.inl) ++ Q.atoms.map (Atom.map Sum.inr)⟩

private theorem obs_map {I J : Type} (a : List (Atom I)) (e : I → J) (S : Example) (v : J → S.V) :
    obs (a.map (Atom.map e)) S v = obs a S (v ∘ e) := by
  simp only [obs,List.map_map]
  rfl

theorem density_disjoint (P Q : Test) (S : Example) :
    density (disjoint P Q) S = density P S * density Q S := by
  classical
  let e := Equiv.sumPiEquivProdPi (fun _ : P.coords ⊕ Q.coords => S.V)
  have mass (v : P.coords ⊕ Q.coords → S.V) :
      sampleMass S v = sampleMass S (e v).1 * sampleMass S (e v).2 :=
    Fintype.prod_sum_type _
  have o (v : P.coords ⊕ Q.coords → S.V) :
      obs (disjoint P Q).atoms S v = obs P.atoms S (e v).1 * obs Q.atoms S (e v).2 := by
    change obs (_ ++ _) S v = _
    rw [show ∀ a b : List (Atom (P.coords ⊕ Q.coords)), obs (a++b) S v = obs a S v * obs b S v
      by intro a b; simp [obs], obs_map, obs_map]
    rfl
  have hp := expect_product (sampleMass S) (obs P.atoms S) (sampleMass S) (obs Q.atoms S)
  unfold density
  rw [← hp]
  unfold FlagSampling.expect
  apply Finset.sum_equiv e (fun _ => ⟨fun _ => @Finset.mem_univ _ _ _, fun _ => @Finset.mem_univ _ _ _⟩)
  intro v _
  change sampleMass S v * obs (disjoint P Q).atoms S v = _
  rw [mass,o]
  rfl

def feeTest (c : Color) : Test := ⟨Fin 2,inferInstance,inferInstance,[⟨0,1,some c⟩,⟨0,1,none⟩]⟩

theorem density_fee (S : Example) (c : Color) : density (feeTest c) S = S.model.fee c := by
  classical
  let e := finTwoArrowEquiv S.V
  let F (p : S.V × S.V) := S.model.vertexMass p.1 *
    (S.model.vertexMass p.2 * S.model.colorWeight c p.1 p.2)
  have hp : density (feeTest c) S = ∑ p, F p := by
    unfold density FlagSampling.expect
    apply Finset.sum_equiv e (fun _ => ⟨fun _ => @Finset.mem_univ _ _ _, fun _ => @Finset.mem_univ _ _ _⟩)
    intro v _
    change (∏ i : Fin 2, S.model.vertexMass (v i)) *
      ((S.model.indicator c (v 0) (v 1)) * (S.model.weight (v 0) (v 1) * 1)) = _
    change _ = S.model.vertexMass (v 0) * (S.model.vertexMass (v 1) * S.model.colorWeight c (v 0) (v 1))
    by_cases h : S.model.color (v 0) (v 1) = c <;>
      simp [Fin.prod_univ_two,FiniteModel.indicator,FiniteModel.colorWeight,h,mul_assoc]
  rw [hp,Fintype.sum_prod_type]
  simp only [F,FiniteModel.fee,FiniteModel.rowFee,FlagSampling.expect,Finset.mul_sum]

noncomputable def U : Ultrafilter ℕ := Ultrafilter.of atTop

noncomputable def limit (S : ℕ → Example) (T : Test) : ↥(Set.Icc (0:ℝ) 1) :=
  (U.map (fun n => (⟨density T (S n),density_box ..⟩ : ↥(Set.Icc (0:ℝ) 1)))).lim

theorem tendsto_limit (S : ℕ → Example) (T : Test) :
    Tendsto (fun n => density T (S n)) (↑U : Filter ℕ) (𝓝 (limit S T : ℝ)) := by
  let f (n : ℕ) : ↥(Set.Icc (0:ℝ) 1) := ⟨density T (S n), density_box ..⟩
  have hp : Tendsto f (↑U : Filter ℕ) (𝓝 (limit S T)) := (U.map f).le_nhds_lim
  exact continuous_subtype_val.continuousAt.tendsto.comp hp

/-- Simultaneous extraction for every finite color and weight monomial.
One real finite model in each position witnesses all tests simultaneously. -/
theorem counterexample_multiplicative_limit (h : ¬ CoverJacobsonLowerBound) :
    ∃ t : ℝ, t < 1/10 ∧
      (∀ v ∈ closure FiniteModel.attainable, t ≤ max v.1 v.2) ∧
      ∃ S : ℕ → Example, ∃ L : Test → ↥(Set.Icc (0:ℝ) 1),
        (∀ T, Tendsto (fun n => density T (S n)) (↑U : Filter ℕ) (𝓝 (L T : ℝ))) ∧
        (∀ P Q, (L (disjoint P Q) : ℝ) = (L P : ℝ) * (L Q : ℝ)) ∧
        ∀ c, (L (feeTest c) : ℝ) = t := by
  obtain ⟨t,ht,_,hm,seq,hseq,hs⟩ := FiniteModel.cheap_balanced_fee_limit h
  have pick (i : ℕ) : ∃ S : Example, S.model.bothFees = seq i := by
    obtain ⟨A,ins,M,he⟩ := hseq i
    exact ⟨⟨A,ins,M⟩,he⟩
  choose S hS using pick
  refine ⟨t,ht,hm,S,limit S,tendsto_limit S,?_,?_⟩
  · intro P Q
    have hlim := (tendsto_limit S P).mul (tendsto_limit S Q)
    apply tendsto_nhds_unique (tendsto_limit S (disjoint P Q))
    simpa only [density_disjoint] using hlim
  · intro c
    apply tendsto_nhds_unique (tendsto_limit S (feeTest c))
    simp only [density_fee]
    have hu := hs.mono_left (show (↑U : Filter ℕ) ≤ atTop from Ultrafilter.of_le _)
    cases c with
    | red =>
      have he (i : ℕ) := congrArg Prod.fst (hS i)
      have hfst : Tendsto (fun n => (seq n).1) (↑U : Filter ℕ) (𝓝 t) :=
        continuous_fst.continuousAt.tendsto.comp hu
      simpa only [← he,FiniteModel.bothFees] using hfst
    | blue =>
      have he (i : ℕ) := congrArg Prod.snd (hS i)
      have hsnd : Tendsto (fun n => (seq n).2) (↑U : Filter ℕ) (𝓝 t) :=
        continuous_snd.continuousAt.tendsto.comp hu
      simpa only [← he,FiniteModel.bothFees] using hsnd

end Jacobson.MomentLimit

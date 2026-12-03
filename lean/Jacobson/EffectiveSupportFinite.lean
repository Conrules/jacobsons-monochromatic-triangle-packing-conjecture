import Jacobson.EffectiveSupportMoments
import Jacobson.EffectiveSupportRoots

open scoped BigOperators

namespace Jacobson.EffectiveSupport

/-- A finite two-color triangle cover. True denotes blue. Loops are
ignored in the triangle constraints and in off-diagonal statistics. -/
structure FiniteCover (V : Type*) where
  color : V → V → Bool
  weight : V → V → ℝ
  color_symm : ∀ u v, color u v = color v u
  weight_symm : ∀ u v, weight u v = weight v u
  weight_nonneg : ∀ u v, 0 ≤ weight u v
  weight_le_one : ∀ u v, weight u v ≤ 1
  triangle : ∀ ⦃u v w⦄, u ≠ v → u ≠ w → v ≠ w →
    color u v = color u w → color u v = color v w →
    1 ≤ weight u v + weight u w + weight v w

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def pairAverage (f : V → V → ℝ) : ℝ :=
  average (fun u => average (f u))

omit [DecidableEq V] in
theorem pairAverage_add (f g : V → V → ℝ) :
    pairAverage (fun u v => f u v + g u v) = pairAverage f + pairAverage g := by
  unfold pairAverage
  simp_rw [average_add]

omit [DecidableEq V] in
theorem pairAverage_mono {f g : V → V → ℝ} (h : ∀ u v, f u v ≤ g u v) :
    pairAverage f ≤ pairAverage g :=
  average_mono fun u => average_mono (h u)

noncomputable def loopDensity (V : Type*) [Fintype V] : ℝ := 1 / (Fintype.card V : ℝ)

theorem pairAverage_diag [Nonempty V] :
    pairAverage (fun u v : V => flag (u = v)) = loopDensity V := by
  have hrow (u : V) : (∑ v : V, flag (u = v)) = 1 := by
    simp [flag]
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos (α := V)))
  unfold pairAverage loopDensity
  simp only [average, hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

namespace FiniteCover

variable (G : FiniteCover V)

noncomputable def low (u v : V) : Bool := decide (u ≠ v ∧ G.weight u v < 1/3)

omit [Fintype V] in
theorem low_diag (u : V) : G.low u u = false := by simp [low]

omit [Fintype V] in
theorem low_symm (u v : V) : G.low u v = G.low v u := by
  unfold low
  rw [G.weight_symm u v]
  congr 1
  exact propext (and_congr ne_comm Iff.rfl)

omit [Fintype V] in
theorem no_mono_low : NoMonochromaticTriangle G.low G.color := by
  intro u v w huv huw hvw ⟨hc₁, hc₂⟩
  simp only [low, decide_eq_true_eq] at huv huw hvw
  exact (G.triangle huv.1 huw.1 hvw.1 hc₁ hc₂).not_gt
    (by linarith only [huv.2, huw.2, hvw.2])

noncomputable def highRed (u v : V) : ℝ :=
  flag (u ≠ v ∧ G.color u v = false ∧ 1/3 ≤ G.weight u v)

noncomputable def highBlue (u v : V) : ℝ :=
  flag (u ≠ v ∧ G.color u v = true ∧ 1/3 ≤ G.weight u v)

noncomputable def highRedDensity : ℝ := pairAverage G.highRed

noncomputable def highBlueDensity : ℝ := pairAverage G.highBlue

noncomputable def blueSupport (q : ℝ) (u v : V) : ℝ :=
  if u ≠ v ∧ G.color u v = true then clipped (1-q) (G.weight u v) else 0

noncomputable def supportDensity (q : ℝ) : ℝ := pairAverage (G.blueSupport q)

omit [Fintype V] in
theorem miss_eq (u v : V) :
    miss G.low u v = G.highRed u v + G.highBlue u v + flag (u = v) := by
  by_cases hd : u = v
  · simp [miss, low, highRed, highBlue, flag, hd]
  by_cases hw : 1/3 ≤ G.weight u v
  · cases hc : G.color u v <;>
      simp [miss, low, highRed, highBlue, flag, hd, hc, hw, not_lt.mpr hw]
  · cases hc : G.color u v <;>
      simp [miss, low, highRed, highBlue, flag, hd, hc, hw, lt_of_not_ge hw]

theorem missingDensity [Nonempty V] :
    pairAverage (miss G.low) = G.highRedDensity + G.highBlueDensity + loopDensity V := by
  unfold highRedDensity highBlueDensity
  rw [show miss G.low = fun u v => G.highRed u v + G.highBlue u v + flag (u = v) from
    funext fun u => funext fun v => G.miss_eq u v]
  rw [pairAverage_add, pairAverage_add, pairAverage_diag]

omit [Fintype V] in
theorem high_of_ne_not_low {u v : V} (h₁ : u ≠ v) (h₂ : G.low u v = false) :
    1/3 ≤ G.weight u v := by
  have h' : ¬ (u ≠ v ∧ G.weight u v < 1/3) := of_decide_eq_false h₂
  exact not_lt.mp (fun hw => h' ⟨h₁,hw⟩)

/-- Five chosen roots ordered by their blue cycle. The label retains
the greedy assignment after reindexing. -/
structure FiveClasses (G : FiniteCover V) [DecidableEq V] where
  root : Fin 5 → V
  label : V → Fin 5
  root_adj : ∀ {i j}, i ≠ j → G.low (root i) (root j) = true
  root_color : ∀ {i j}, i ≠ j → G.color (root i) (root j) = Pentagon.red i j
  missing : ∀ v, G.low (root (label v)) v = false
  min_missing : ∀ v, (missingNeighbors G.low (root (label v))).card ≤
    (missingNeighbors G.low v).card

theorem fiveClasses [Nonempty V]
    (hmass : G.highRedDensity + G.highBlueDensity + loopDensity V < 1/4) :
    Nonempty G.FiveClasses := by
  obtain ⟨P⟩ := nonemptyGreedyPartition G.low G.low_diag G.low_symm Finset.univ
  have hsmall : pairAverage (miss G.low) < 1/4 := G.missingDensity ▸ hmass
  have hsize := P.size_eq_five (P.size_le_five G.no_mono_low) hsmall
  let idx : Fin 5 ≃ Fin P.size := finCongr hsize.symm
  let r (i : Fin 5) := P.root (idx i)
  have hadj {i j} (hne : i ≠ j) : G.low (r i) (r j) = true :=
    P.root_adj (fun he => hne (idx.injective he))
  obtain ⟨e, he⟩ := complement_cycles (fun i j => G.color (r i) (r j))
    (fun i j => G.color_symm (r i) (r j))
    (fun i j k hi hj hk => G.no_mono_low (hadj hi) (hadj hj) (hadj hk))
  let equiv := e.trans idx
  let root := P.root ∘ equiv
  let label := equiv.symm ∘ P.label
  have hrl (v : V) : root (label v) = P.root (P.label v) := by
    simp [root, label]
  refine ⟨⟨root, label, ?_, ?_, ?_, ?_⟩⟩
  · intro i j hne
    exact hadj (fun h => hne (e.injective h))
  · intro i j hne
    exact he i j hne
  · intro v
    rw [hrl]
    exact P.missing ⟨v, Finset.mem_univ v⟩
  · intro v
    rw [hrl]
    exact P.min_missing ⟨v, Finset.mem_univ v⟩

namespace FiveClasses

variable {G} (C : G.FiveClasses)

noncomputable def bad : ℝ := badMass G.low C.root C.label

noncomputable def imbalance : ℝ := squares (centered (classMass C.label))

noncomputable def mass : Fin 5 → ℝ := goodMass G.low C.root C.label

theorem greedyBounds [Nonempty V] :
    GreedyBounds C.imbalance C.bad G.highRedDensity (G.highBlueDensity+loopDensity V) := by
  refine greedy_of_five_classes (classMass C.label) (rootMiss G.low C.root)
    rfl (classMass_sum C.label) (classMass_nonneg C.label)
    (classMass_le_rootMiss G.low C.root C.label C.missing)
    (average_nonneg fun _ => flag_nonneg _) (badMass_le_rootMiss_sum G.low C.root C.label C.missing) ?_
  have h := classMass_rootMiss_le G.low C.root C.label C.min_missing
  change _ ≤ pairAverage (miss G.low) at h
  rw [G.missingDensity] at h
  linarith only [h]

theorem good_is_clone (u : V) (hu : good G.low C.root C.label u) :
    Pentagon.Clone (fun j => G.color u (C.root j)) (C.label u) :=
  good_word_is_clone C.root G.no_mono_low C.root_adj C.root_color hu G.low_symm

theorem sameClass_not_low {u v : V}
    (hu : good G.low C.root C.label u) (hv : good G.low C.root C.label v)
    (heq : C.label u = C.label v) : G.low u v = false := by
  apply Bool.eq_false_of_not_eq_true
  intro huv
  obtain ⟨j, _, _, hj, _, hc, _⟩ := Pentagon.internal_witnesses (C.label u) (G.color u v)
  have hjv : j ≠ C.label v := by rwa [← heq]
  have hju := C.good_is_clone u hu j hj
  have hjv' := C.good_is_clone v hv j hjv
  rw [← heq] at hjv'
  have hau : G.low u (C.root j) = true := (G.low_symm _ _).trans (hu j hj)
  have hav : G.low v (C.root j) = true := (G.low_symm _ _).trans (hv j hjv)
  exact G.no_mono_low huv hau hav ⟨(hju.trans hc).symm,(hjv'.trans hc).symm⟩

theorem wrongCross_not_low {u v : V}
    (hu : good G.low C.root C.label u) (hv : good G.low C.root C.label v)
    (hne : C.label u ≠ C.label v)
    (hw : G.color u v ≠ Pentagon.red (C.label u) (C.label v)) :
    G.low u v = false := by
  apply Bool.eq_false_of_not_eq_true
  intro huv
  obtain ⟨j, ⟨hj, hjv, hc, hc'⟩, _⟩ :=
    Pentagon.wrong_cross_witness_unique (C.label u) (C.label v) hne
  have hn : (!(Pentagon.red (C.label u) (C.label v))) = G.color u v := by
    cases h₁ : Pentagon.red (C.label u) (C.label v) <;>
      cases h₂ : G.color u v <;> simp_all
  have hju := (C.good_is_clone u hu j hj).trans (hc.trans hn)
  have hjv' := (C.good_is_clone v hv j hjv).trans (hc'.trans hn)
  have hau : G.low u (C.root j) = true := (G.low_symm _ _).trans (hu j hj)
  have hav : G.low v (C.root j) = true := (G.low_symm _ _).trans (hv j hjv)
  exact G.no_mono_low huv hau hav ⟨hju.symm, hjv'.symm⟩

end FiveClasses

end FiniteCover

#print axioms FiniteCover.fiveClasses
#print axioms FiniteCover.FiveClasses.greedyBounds
#print axioms FiniteCover.FiveClasses.sameClass_not_low
#print axioms FiniteCover.FiveClasses.wrongCross_not_low

end Jacobson.EffectiveSupport

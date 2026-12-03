import Jacobson.CertificateFlagLayout

namespace Jacobson.Certificate.Flags

open Sampling MeasureTheory
open Jacobson.MeasuredFlagSampling

private theorem indexedFeatureValue (weight : Nat → Real) (monomials : List Monomial)
    (index : Fin n) (flag : Nat → Nat) (start : Nat) :
    featureValue weight index ((monomials.zipIdx start).filterMap fun (monomial, mark) =>
      if valid : flag mark < n then some (⟨flag mark, valid⟩, monomial) else none) =
      ((monomials.zipIdx start).map fun (monomial, mark) =>
        if flag mark = index.val then monomialValue weight monomial else 0).sum := by
  induction monomials generalizing start with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.zipIdx_cons, List.filterMap_cons, List.map_cons, List.sum_cons]
    by_cases valid : flag start < n
    · simp [valid, featureValue, Fin.ext_iff, ih]
    · have distinct : flag start ≠ index.val := fun h => valid (h ▸ index.isLt)
      simp [valid, distinct, ih]

def vectorFromWeights (scheme : Scheme) (mask : Nat) (values : List Real) (index : Fin n) : Real :=
  (values.zipIdx.map fun (value, mark) =>
    if scheme.flagIndex mask mark = index.val then value else 0).sum

private theorem zipIdx_map {α β : Type*} (f : α → β) (xs : List α) (offset : Nat) :
    (xs.map f).zipIdx offset = (xs.zipIdx offset).map (fun (x,i) => (f x,i)) := by
  induction xs generalizing offset with
  | nil => rfl
  | cons hd tl ih => simp [List.zipIdx_cons, ih]

theorem features_eq_vector (scheme : Scheme) (hostMask : Nat) (right : Bool) (weight : Nat → Real)
    (index : Fin n) :
    featureValue weight index (scheme.flagFeatures n hostMask right) =
      vectorFromWeights scheme (Cost.extractMask hostMask (scheme.size.attachmentEdges right))
        (1 :: (scheme.markerEdges right).map weight) index := by
  unfold Scheme.flagFeatures
  rw [indexedFeatureValue]
  unfold vectorFromWeights
  rw [show (1 :: (scheme.markerEdges right).map weight) =
    ([] :: (scheme.markerEdges right).map (fun e => [e])).map (monomialValue weight) by
      simp [monomialValue]]
  simp only [zipIdx_map, List.map_map, Function.comp_def]

section Sample

variable {Ω : Type*} [MeasurableSpace Ω]

def selectedRootColor (K : DecoratedSampler Ω) (size : RootSize)
    (root : RootSlot size → Ω) (edge : Nat) : Bool :=
  ((rootSeed size root edge).map K.color).getD false

def selectedRootWeight (K : DecoratedSampler Ω) (size : RootSize)
    (root : RootSlot size → Ω) (edge : Nat) : Real :=
  ((rootSeed size root edge).map K.weight).getD 0

def selectedAttachmentMask (K : DecoratedSampler Ω) (size : RootSize)
    (root : RootSlot size → Ω) (aux : AuxSlot size → Ω) : Nat :=
  encodeBits ((size.attachmentEdges false).map fun e => K.color (attachmentSeed size root aux e))

def selectedRootMask (K : DecoratedSampler Ω) (size : RootSize)
    (root : RootSlot size → Ω) : Nat :=
  encodeBits (size.rootEdges.map (selectedRootColor K size root))

def selectedMarkerWeight (K : DecoratedSampler Ω) (size : RootSize)
    (root : RootSlot size → Ω) (aux : AuxSlot size → Ω) (edge : Nat) : Real :=
  if size.rootEdges.contains edge then selectedRootWeight K size root edge
  else K.weight (attachmentSeed size root aux edge)

def attachmentVector (K : DecoratedSampler Ω) (scheme : Scheme)
    (root : RootSlot scheme.size → Ω) (aux : AuxSlot scheme.size → Ω) (index : Fin n) : Real :=
  vectorFromWeights scheme (selectedAttachmentMask K scheme.size root aux)
    (1 :: (scheme.markerEdges false).map (selectedMarkerWeight K scheme.size root aux)) index

private theorem sideEdge_lt (size : RootSize) (right : Bool) (e : Nat)
    (h : e ∈ size.attachmentEdges false) :
    sideEdge size right e < 15 := by
  have all : ((size.attachmentEdges right).all (· < 15)) = true := by
    cases size <;> cases right <;> decide
  have member : sideEdge size right e ∈ size.attachmentEdges right := by
    rw [attachmentEdges_image]
    exact List.mem_map_of_mem h
  exact of_decide_eq_true (List.all_eq_true.mp all _ member)

theorem selectedRootMask_sample (K : DecoratedSampler Ω) (size : RootSize) (u : Slot → Ω) :
    selectedRootMask K size (rootDraw size u) =
      Cost.extractMask (hostMask K u) size.rootEdges := by
  rw [selectedRootMask, extractMask_eq_encodeBits]
  congr 1
  apply List.map_congr_left
  intro edge h
  rw [selectedRootColor, rootSeed_sample _ _ _ h, hostMask_testBit K u (rootEdges_lt _ _ h)]
  rfl

theorem selectedAttachmentMask_sample (K : DecoratedSampler Ω) (size : RootSize)
    (right : Bool) (u : Slot → Ω) :
    selectedAttachmentMask K size (rootDraw size u) (auxDraw size right u) =
      Cost.extractMask (hostMask K u) (size.attachmentEdges right) := by
  rw [selectedAttachmentMask, extractMask_eq_encodeBits, attachmentEdges_image size right, List.map_map]
  congr 1
  apply List.map_congr_left
  intro edge h
  rw [attachmentSeed_sample _ _ _ _ h, Function.comp_apply,
    hostMask_testBit K u (sideEdge_lt _ _ _ h)]

private theorem selectedMarker_sample (K : DecoratedSampler Ω) (scheme : Scheme)
    (right : Bool) (u : Slot → Ω) (e : Nat) (member : e ∈ scheme.markerEdges false) :
    selectedMarkerWeight K scheme.size (rootDraw scheme.size u) (auxDraw scheme.size right u) e =
      K.weight (fullSeed u (markerEdge scheme.size right e)) := by
  unfold selectedMarkerWeight markerEdge
  by_cases root : scheme.size.rootEdges.contains e
  · rw [if_pos root, if_pos root, selectedRootWeight, rootSeed_sample _ _ _ (List.contains_iff_mem.mp root)]
    rfl
  · have child : e ∈ scheme.size.attachmentEdges false := by
      unfold Scheme.markerEdges at member
      split at member
      · exact (List.mem_append.mp member).resolve_right (fun h => root (List.contains_iff_mem.mpr h))
      · simp at member
    rw [if_neg root, if_neg root, attachmentSeed_sample _ _ _ _ child]

theorem attachmentVector_sample (K : DecoratedSampler Ω) (scheme : Scheme)
    (right : Bool) (u : Slot → Ω) (index : Fin n) :
    attachmentVector K scheme (rootDraw scheme.size u) (auxDraw scheme.size right u) index =
      featureValue (fun e => K.weight (fullSeed u e)) index
        (scheme.flagFeatures n (hostMask K u) right) := by
  rw [attachmentVector, selectedAttachmentMask_sample, features_eq_vector, markerEdges_image scheme right,
    List.map_map]
  congr 2
  apply List.map_congr_left
  intro e he
  exact selectedMarker_sample K scheme right u e he

def RootFactor.usesRootOnly (factor : RootFactor) (size : RootSize) : Prop :=
  ∀ term ∈ factor.poly size, ∀ edge ∈ term.1, edge ∈ size.rootEdges

def RootFactor.checkRoots (factor : RootFactor) (size : RootSize) : Bool :=
  (factor.poly size).all fun (monomial,_) => monomial.all fun e => size.rootEdges.contains e

theorem RootFactor.checkRoots_sound (factor : RootFactor) (size : RootSize)
    (accepted : factor.checkRoots size = true) : factor.usesRootOnly size := by
  intro term ht edge he
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp accepted term ht) edge he)

private theorem polynomialValue_agree (poly : SparsePolynomial) (first second : Nat → Real)
    (agreement : ∀ term ∈ poly, ∀ edge ∈ term.1, first edge = second edge) :
    polynomialValue first poly = polynomialValue second poly := by
  unfold polynomialValue
  congr 1
  apply List.map_congr_left
  intro term hterm
  rcases term with ⟨m,c⟩
  change (c : Real) * (m.map first).prod = (c : Real) * (m.map second).prod
  rw [List.map_congr_left (agreement (m,c) hterm)]

def weightedRootFactor (K : DecoratedSampler Ω) (family : Family)
    (root : RootSlot family.scheme.size → Ω) : Real :=
  if selectedRootMask K family.scheme.size root = family.rootMask then
    polynomialValue (selectedRootWeight K family.scheme.size root)
      (family.factor.poly family.scheme.size)
  else 0

theorem weightedRootFactor_sample (K : DecoratedSampler Ω) (family : Family)
    (checked : family.factor.usesRootOnly family.scheme.size) (u : Slot → Ω) :
    weightedRootFactor K family (rootDraw family.scheme.size u) =
      if family.applies (hostMask K u) then
        polynomialValue (fun e => K.weight (fullSeed u e)) (family.factor.poly family.scheme.size)
      else 0 := by
  have samePoly : polynomialValue (selectedRootWeight K family.scheme.size
      (rootDraw family.scheme.size u)) (family.factor.poly family.scheme.size) =
        polynomialValue (fun e => K.weight (fullSeed u e)) (family.factor.poly family.scheme.size) := by
    apply polynomialValue_agree
    intro term ht e he
    rw [selectedRootWeight, rootSeed_sample _ _ _ (checked term ht e he)]
    rfl
  rw [weightedRootFactor, selectedRootMask_sample, samePoly, Family.applies]
  simp [beq_iff_eq]

theorem Family.sample_value (K : DecoratedSampler Ω) (family : Family)
    (checked : family.factor.usesRootOnly family.scheme.size) (u : Slot → Ω) :
    polynomialValue (fun e => K.weight (fullSeed u e)) (family.polynomial (hostMask K u)) =
      -(weightedRootFactor K family (rootDraw family.scheme.size u) *
        RootedGram.pairScore family.dimension family.values.toList
          (fun i auxiliary => attachmentVector K family.scheme (rootDraw family.scheme.size u) auxiliary i)
          (auxDraw family.scheme.size false u, auxDraw family.scheme.size true u)) := by
  rw [Family.polynomial_value, weightedRootFactor_sample K family checked]
  unfold RootedGram.pairScore
  simp only [attachmentVector_sample]
  split <;> simp_all

end Sample

section FiniteSample

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The root and the two attachment blocks use disjoint seed coordinates,
with the root then held fixed during the two attachment draws. -/
theorem integrateLayout (size : RootSize) (μ : Measure V) [IsProbabilityMeasure μ]
    (f : (RootSlot size → V) → (AuxSlot size → V) → (AuxSlot size → V) → Real) :
    (∫ u : Slot → V, f (rootDraw size u) (auxDraw size false u) (auxDraw size true u)
      ∂(Measure.pi fun _ : Slot => μ)) =
      ∫ root : RootSlot size → V, (∫ p : (AuxSlot size → V) × (AuxSlot size → V),
        f root p.1 p.2 ∂(Measure.pi fun _ : AuxSlot size => μ).prod
          (Measure.pi fun _ : AuxSlot size => μ)) ∂(Measure.pi fun _ : RootSlot size => μ) := by
  let rootLaw := Measure.pi (fun _ : RootSlot size => μ)
  let spareLaw := Measure.pi (fun _ : SpareSlot size => μ)
  let auxLaw := Measure.pi (fun _ : AuxSlot size => μ)
  let pairLaw := Measure.pi (fun _ : AuxSlot size ⊕ AuxSlot size => μ)
  let remainingLaw := Measure.pi (fun _ : (AuxSlot size ⊕ AuxSlot size) ⊕ SpareSlot size => μ)
  let g (root : RootSlot size → V) (aux : (AuxSlot size ⊕ AuxSlot size) → V) :=
    f root (fun i => aux (.inl i)) (fun i => aux (.inr i))
  let h (p : (RootSlot size → V) × (((AuxSlot size ⊕ AuxSlot size) ⊕ SpareSlot size) → V)) :=
    g p.1 (fun i => p.2 (.inl i))
  have splitRoot := (splitCoordinates_preserves (coordinates size) μ).integral_comp' h
  have e₁ (u : Slot → V) :
      h (splitCoordinates (coordinates size) u) =
        f (rootDraw size u) (auxDraw size false u) (auxDraw size true u) := by
    simp only [h, g, splitCoordinates_snd]
    rfl
  have integralRemaining (root : RootSlot size → V) :
      (∫ rest, h (root,rest) ∂remainingLaw) =
        ∫ aux : (AuxSlot size → V) × (AuxSlot size → V), f root aux.1 aux.2
          ∂auxLaw.prod auxLaw := by
    let e := Equiv.refl ((AuxSlot size ⊕ AuxSlot size) ⊕ SpareSlot size)
    let d := Equiv.refl (AuxSlot size ⊕ AuxSlot size)
    have splitRest := (splitCoordinates_preserves e μ).integral_comp'
      (fun p : ((AuxSlot size ⊕ AuxSlot size) → V) × (SpareSlot size → V) =>
        g root p.1)
    have splitAux := (splitCoordinates_preserves d μ).integral_comp'
      (fun p : (AuxSlot size → V) × (AuxSlot size → V) => f root p.1 p.2)
    have restProjection (v : ((AuxSlot size ⊕ AuxSlot size) ⊕ SpareSlot size) → V) :
        (splitCoordinates e v).1 = fun i => v (.inl i) := rfl
    have leftProjection (v : (AuxSlot size ⊕ AuxSlot size) → V) :
        (splitCoordinates d v).1 = fun i => v (.inl i) := rfl
    have rightProjection (v : (AuxSlot size ⊕ AuxSlot size) → V) :
        (splitCoordinates d v).2 = fun i => v (.inr i) := rfl
    have ignore := ignore_independent_block pairLaw spareLaw (g root)
    calc
      _ = ∫ p : ((AuxSlot size ⊕ AuxSlot size) → V) × (SpareSlot size → V),
          g root p.1 ∂pairLaw.prod spareLaw := by
        simpa only [remainingLaw, pairLaw, spareLaw, Function.comp_apply, restProjection, h] using splitRest
      _ = ∫ p, g root p ∂pairLaw := ignore
      _ = _ := by
        simpa only [pairLaw, auxLaw, Function.comp_apply, leftProjection, rightProjection, g] using splitAux
  calc
    _ = ∫ p, h p ∂rootLaw.prod remainingLaw := by
      simpa only [rootLaw, remainingLaw, Function.comp_apply, e₁] using splitRoot
    _ = ∫ root, (∫ rest, h (root,rest) ∂remainingLaw) ∂rootLaw :=
      integral_prod h .of_finite
    _ = _ := by simp_rw [integralRemaining]; rfl

omit [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] in
private theorem rootDraw_surjective (size : RootSize) [Nonempty V] :
    Function.Surjective (rootDraw (Ω := V) size) := by
  intro root
  let defaultSeed : V := Classical.choice ‹Nonempty V›
  let extend : Layout size → V := Sum.elim root (fun _ => defaultSeed)
  refine ⟨extend ∘ (coordinates size).symm, ?_⟩
  funext i
  change extend ((coordinates size).symm (coordinates size (.inl i))) = root i
  rw [Equiv.symm_apply_apply]
  rfl

theorem Family.finite_integral_nonpositive [Nonempty V] (M : FiniteModel V)
    (family : Family) (localFactor : family.factor.usesRootOnly family.scheme.size)
    (factorSound : FactorSound family.scheme family.rootMask family.factor)
    (psd : ∀ vector, 0 ≤ PackedGram.matrixValue family.dimension family.values.toList vector) :
    (∫ u : Slot → V,
      polynomialValue (fun e => M.sampler.weight (fullSeed u e)) (family.polynomial (hostMask M.sampler u))
      ∂(Measure.pi fun _ : Slot => M.seedMeasure)) ≤ 0 := by
  let size := family.scheme.size
  let rootLaw := Measure.pi (fun _ : RootSlot size => M.seedMeasure)
  let childLaw := Measure.pi (fun _ : AuxSlot size => M.seedMeasure)
  let factor := weightedRootFactor M.sampler family
  let test root (i : Fin family.dimension) auxiliary :=
    attachmentVector M.sampler family.scheme root auxiliary i
  have hfactor : ∀ root, 0 ≤ factor root := by
    intro root
    obtain ⟨sample, rfl⟩ := rootDraw_surjective (V := V) size root
    have hf := samplerMaskFeasible M sample
    rw [show factor = weightedRootFactor M.sampler family from rfl,
      weightedRootFactor_sample M.sampler family localFactor]
    split
    · rename_i ha
      exact factorSound _ _ (beq_iff_eq.mp ha) hf
    · exact le_rfl
  have hnonpos := RootedGram.negative_rooted_score_nonpositive family.dimension
    family.values.toList psd rootLaw (fun _ => childLaw) test factor
    (Filter.Eventually.of_forall hfactor)
    (Filter.Eventually.of_forall fun _ _ _ => Integrable.of_finite)
  have partition :
      (∫ u : Slot → V,
        polynomialValue (fun e => M.sampler.weight (fullSeed u e))
          (family.polynomial (hostMask M.sampler u)) ∂(Measure.pi fun _ : Slot => M.seedMeasure)) =
        ∫ r : RootSlot size → V,
          (∫ p : (AuxSlot size → V) × (AuxSlot size → V),
            -(factor r * RootedGram.pairScore family.dimension family.values.toList (test r) p)
            ∂childLaw.prod childLaw) ∂rootLaw := by
    simp_rw [Family.sample_value M.sampler family localFactor]
    exact integrateLayout size M.seedMeasure fun root left right =>
      -(factor root * RootedGram.pairScore family.dimension family.values.toList (test root) (left,right))
  rw [partition]
  simpa only [integral_neg, integral_const_mul] using hnonpos

theorem rootedPolynomial_finite_integral_nonpositive [Nonempty V] (M : FiniteModel V)
    (families : List Family)
    (valid : ∀ family ∈ families, family.factor.usesRootOnly family.scheme.size ∧
      FactorSound family.scheme family.rootMask family.factor ∧
      ∀ vector, 0 ≤ PackedGram.matrixValue family.dimension family.values.toList vector) :
    (∫ u : Slot → V,
      polynomialValue (fun e => M.sampler.weight (fullSeed u e))
        (rootedPolynomial families (hostMask M.sampler u)) ∂(Measure.pi fun _ : Slot => M.seedMeasure)) ≤ 0 := by
  induction families with
  | nil => simp [rootedPolynomial]
  | cons family tail ih =>
    have hh := valid family List.mem_cons_self
    have ht (family) (occurs : family ∈ tail) := valid family (List.mem_cons_of_mem _ occurs)
    simp only [rootedPolynomial, List.flatMap_cons, polynomialValue_append]
    rw [integral_add .of_finite .of_finite]
    exact add_nonpos (family.finite_integral_nonpositive M hh.1 hh.2.1 hh.2.2) (ih ht)

end FiniteSample

end Jacobson.Certificate.Flags

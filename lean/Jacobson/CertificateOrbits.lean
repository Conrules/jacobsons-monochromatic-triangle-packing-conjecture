import Jacobson.CertificateProjected
import Mathlib.Data.List.Perm.Basic

namespace Jacobson.Certificate.Orbits

open Projected

private def radixSplit {α : Type} (bit : α → Bool) : List α → List α × List α
  | [] => ([], [])
  | hd :: tail =>
    match radixSplit bit tail with
    | (low, high) => if bit hd then (low, hd :: high) else (hd :: low, high)

private theorem radixSplit_filters {α : Type} (bit : α → Bool) (values : List α) :
    radixSplit bit values = (values.filter fun v => !bit v, values.filter bit) := by
  induction values with
  | nil => rfl
  | cons hd tl ih =>
    cases h : bit hd <;> simp [radixSplit, ih, h]

/-- Stable radix sorting is used only to check a permutation of positions.
The soundness proof does not rely on the number of radix passes. -/
def radixSortBy {α : Type} (key : α → Nat) : Nat → List α → List α
  | 0, values => values
  | k + 1, values =>
    match radixSplit (fun i => (key i).testBit k) values with
    | (low, high) => radixSortBy key k low ++ radixSortBy key k high

theorem radixSortBy_perm {α : Type} (key : α → Nat) (bits : Nat) (values : List α) :
    (radixSortBy key bits values).Perm values := by
  induction bits generalizing values with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    rw [radixSortBy, radixSplit_filters]
    apply ((ih _).append (ih _)).trans
    simpa only [Bool.not_not] using List.filter_append_perm (fun i => !(key i).testBit k) values

theorem radixSortBy_step_filters {α : Type} (key : α → Nat) (bit : Nat) (values : List α) :
    radixSortBy key (bit + 1) values =
      radixSortBy key bit (values.filter fun i => !(key i).testBit bit) ++
      radixSortBy key bit (values.filter fun i => (key i).testBit bit) := by
  rw [radixSortBy, radixSplit_filters]

def radixSort := radixSortBy (α := Nat) id

theorem radixSort_perm (bits : Nat) (values : List Nat) :
    (radixSort bits values).Perm values :=
  radixSortBy_perm id bits values

def cubicMonomials : List Monomial :=
  quadraticMonomials ++
    (edgeIndices.flatMap fun i => (edgeIndices.filter (i ≤ ·)).flatMap fun j =>
      (edgeIndices.filter (j ≤ ·)).map fun k => [i, j, k])

def edgeVertices : List (Nat × Nat) :=
  let vertices := List.range 6
  vertices.flatMap fun i => (vertices.filter (i < ·)).map fun j => (i, j)

structure Coordinate where
  mask : Nat
  monomial : Monomial
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Inhabited

abbrev MomentFunction := Coordinate → Real

structure Transport where
  source : Nat
  target : Nat
  vertices : List Nat
  edges : Array Nat
  swapColors : Bool
  deriving Inhabited

def Transport.computedEdges (t : Transport) : Array Nat :=
  (edgeVertices.map fun (a, b) =>
    let i := t.vertices[a]?.getD 0
    let j := t.vertices[b]?.getD 0
    edgeIndex (min i j) (max i j)).toArray

def Transport.check (t : Transport) : Bool :=
  (radixSort 3 t.vertices == List.range 6) &&
  (t.computedEdges == t.edges) &&
  (edgeIndices.all fun e =>
    ((t.source.testBit e) != t.swapColors) == t.target.testBit (t.edges[e]?.getD 0))

def Transport.relabelMonomial (t : Transport) (monomial : Monomial) : Monomial :=
  sortMonomial (monomial.map fun e => t.edges[e]?.getD 0)

theorem Transport.vertex_perm (t : Transport) (accepted : t.check = true) :
    t.vertices.Perm (List.range 6) := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).1
  exact (radixSort_perm 3 t.vertices).symm.trans (beq_iff_eq.mp h ▸ List.Perm.refl _)

theorem Transport.edges_eq (t : Transport) (accepted : t.check = true) :
    t.computedEdges = t.edges :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).2

theorem Transport.colors_eq (t : Transport) (accepted : t.check = true)
    (e : Nat) (occurs : e ∈ edgeIndices) :
    (t.source.testBit e != t.swapColors) = t.target.testBit (t.edges[e]?.getD 0) :=
  beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp accepted).2 e occurs)

/-- Equality of moments under reindexing the six sampled vertices and under
the global color exchange. The latter is needed only after symmetrization. -/
def Invariant (value : MomentFunction) : Prop :=
  ∀ (t : Transport), t.check = true → ∀ m : Monomial,
    m.all (· < 15) = true →
    value ⟨t.target, t.relabelMonomial m⟩ = value ⟨t.source, m⟩

structure Term where
  key : Coordinate
  coefficient : Int
  deriving Inhabited, BEq, ReflBEq, LawfulBEq, DecidableEq

def Term.value (term : Term) (value : MomentFunction) : Real :=
  (term.coefficient : Real) * value term.key

structure RawHost where
  mask : Nat
  degreeThree : Bool
  coefficients : List Int
  deriving Inhabited

def RawHost.basis (host : RawHost) : List Monomial :=
  if host.degreeThree then cubicMonomials else quadraticMonomials

def RawHost.check (host : RawHost) : Bool :=
  host.basis.length == host.coefficients.length

def RawHost.terms (host : RawHost) : List Term :=
  (host.basis.zip host.coefficients).map fun (m, c) => ⟨⟨host.mask, m⟩, c⟩

def RawHost.rawValue (host : RawHost) (value : MomentFunction) : Real :=
  (host.terms.map fun t => t.value value).sum

structure Step where
  position : Nat
  transport : Nat
  term : Term

structure Cell where
  representative : Monomial
  positions : List Step
  deriving Inhabited

structure GroupMap where
  mask : Nat
  sources : List RawHost
  transports : Array Transport
  constant : List Step
  moments : List Cell

def GroupMap.raw (group : GroupMap) : List Term :=
  group.sources.flatMap RawHost.terms

def GroupMap.cell (group : GroupMap) (m : Monomial) (step : Step) : Bool :=
  m.all (· < 15) && step.transport < group.transports.size &&
    let t := group.transports[step.transport]?.getD default
    (t.source == group.mask) &&
      (t.target == step.term.key.mask) &&
      (t.relabelMonomial m == step.term.key.monomial)

def GroupMap.positions (group : GroupMap) : List Step :=
  group.constant ++ group.moments.flatMap Cell.positions

def GroupMap.ordered (group : GroupMap) : List (Term × Nat) :=
  (radixSortBy Step.position 11 group.positions).map fun s => (s.term, s.position)

def GroupMap.check (group : GroupMap) : Bool :=
  group.sources.all RawHost.check &&
    group.transports.toList.all Transport.check &&
    (group.ordered == group.raw.zipIdx) &&
    group.constant.all (group.cell []) &&
    group.moments.all (fun c => c.positions.all (group.cell c.representative))

def stepCoefficients (coordinates : List Step) : List Int :=
  (coordinates.map fun step => step.term.coefficient).filter (· != 0)

def GroupMap.orbit (group : GroupMap) : OrbitGroup :=
  ⟨stepCoefficients group.constant, group.moments.map fun c => stepCoefficients c.positions⟩

def GroupMap.orbitCheck (group : GroupMap) (expected : OrbitGroup) : Bool :=
  (group.orbit.constantParts == expected.constantParts) &&
    (group.orbit.momentParts == expected.momentParts)

theorem GroupMap.orbit_eq_of_check (group : GroupMap) (expected : OrbitGroup)
    (accepted : group.orbitCheck expected = true) : group.orbit = expected := by
  obtain ⟨hc, hm⟩ := Bool.and_eq_true_iff.mp accepted
  have hc' : group.orbit.constantParts = expected.constantParts := beq_iff_eq.mp hc
  have hm' : group.orbit.momentParts = expected.momentParts := beq_iff_eq.mp hm
  generalize group.orbit = actual at hc' hm' ⊢
  cases actual
  cases expected
  simp_all

def GroupMap.rawValue (group : GroupMap) (value : MomentFunction) : Real :=
  (group.raw.map fun t => t.value value).sum

def GroupMap.mass (group : GroupMap) (value : MomentFunction) : Real :=
  value ⟨group.mask, []⟩

def GroupMap.moment (group : GroupMap) (value : MomentFunction) (index : Nat) : Real :=
  value ⟨group.mask, (group.moments[index]?.getD default).representative⟩

theorem GroupMap.cell_term (group : GroupMap) (value : MomentFunction) (symmetric : Invariant value)
    (allTransports : group.transports.toList.all Transport.check = true)
    (m : Monomial) (step : Step) (checked : group.cell m step = true) :
    value step.term.key = value ⟨group.mask, m⟩ := by
  have inequalities := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1
  have wellformed := inequalities.1
  have loc : step.transport < group.transports.size := of_decide_eq_true inequalities.2
  let t := group.transports[step.transport]
  have ht := (Bool.and_eq_true_iff.mp checked).2
  simp only [Array.getElem?_eq_getElem loc, Option.getD_some] at ht
  have source : t.source = group.mask := beq_iff_eq.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1).1
  have target : t.target = step.term.key.mask := beq_iff_eq.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1).2
  have monomial : t.relabelMonomial m = step.term.key.monomial :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp ht).2
  have tmem : t ∈ group.transports.toList := by
    refine List.mem_of_getElem? (i := step.transport) ?_
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem loc]
  have h := symmetric t (List.all_eq_true.mp allTransports t tmem) m wellformed
  rw [source, target, monomial] at h
  exact h

private theorem termValues_sum (group : GroupMap) (value : MomentFunction)
    (coordinates : List Step) (m : Monomial)
    (sameValue : ∀ s ∈ coordinates, value s.term.key = value ⟨group.mask, m⟩) :
    (stepCoefficients coordinates).sum * (value ⟨group.mask, m⟩) =
      (coordinates.map fun s => s.term.value value).sum := by
  induction coordinates with
  | nil => simp [stepCoefficients]
  | cons s rest ih =>
    have hs := sameValue s List.mem_cons_self
    have hr := ih (fun s hm => sameValue s (List.mem_cons_of_mem _ hm))
    let c := s.term.coefficient
    simp only [stepCoefficients, List.map_cons, List.filter_cons, List.sum_cons]
    change ((if c != 0 then c :: stepCoefficients rest else stepCoefficients rest).sum : Int) *
      value ⟨group.mask, m⟩ = s.term.value value +
      (rest.map fun s => s.term.value value).sum
    by_cases hz : c = 0
    · simp only [hz, bne_self_eq_false, Bool.false_eq_true, if_false, Term.value, hs]
      change _ = (c : Real) * _ + _
      rw [hz, Int.cast_zero, zero_mul, zero_add]
      exact hr
    · rw [if_pos (bne_iff_ne.mpr hz), List.sum_cons, Int.cast_add, add_mul]
      rw [Term.value, hs, hr]

theorem map_range_getD {α : Type} [Inhabited α] (raw : Array α) :
    (List.range raw.size).map (fun i => raw[i]?.getD default) = raw.toList := by
  apply List.map_eq_iff.mpr
  intro i
  by_cases h : i < raw.size
  · simp [List.getElem?_range h, Array.getElem?_toList, Array.getElem?_eq_getElem h]
  · have hl : (List.range raw.size).length ≤ i := by simpa using Nat.le_of_not_lt h
    simp [List.getElem?_eq_none hl, Array.getElem?_toList, Array.getElem?_eq_none (Nat.le_of_not_lt h)]

private theorem evaluateMoments_cells (group : GroupMap) (value : MomentFunction)
    (symmetric : Invariant value) (allTransports : group.transports.toList.all Transport.check = true)
    (cells : List Cell)
    (accepted : cells.all (fun c => c.positions.all (group.cell c.representative)) = true) :
    evaluateMoments (cells.map fun c => stepCoefficients c.positions)
      (fun j => value ⟨group.mask, (cells[j]?.getD default).representative⟩) =
    ((cells.flatMap Cell.positions).map fun s => s.term.value value).sum := by
  induction cells with
  | nil => simp [evaluateMoments]
  | cons head rest ih =>
    have hc := Bool.and_eq_true_iff.mp accepted
    have headValue := termValues_sum group value head.positions head.representative
      (fun s hs => group.cell_term value symmetric allTransports head.representative s
        (List.all_eq_true.mp hc.1 s hs))
    simp only [List.map_cons, evaluateMoments, List.getElem?_cons_zero, Option.getD_some,
      List.getElem?_cons_succ, List.flatMap_cons, List.map_append, List.sum_append]
    rw [headValue, ih hc.2]

/-- Every occurrence of a raw coefficient is accounted for exactly once.
The regrouped moment evaluation is consequently equal to the raw sum. -/
theorem GroupMap.evaluate_eq_rawValue (group : GroupMap) (accepted : group.check = true)
    (value : MomentFunction) (symmetric : Invariant value) :
    group.orbit.evaluate (group.mass value) (group.moment value) = group.rawValue value := by
  have h := Bool.and_eq_true_iff.mp accepted
  have hConst := Bool.and_eq_true_iff.mp h.1
  have hOrder := Bool.and_eq_true_iff.mp hConst.1
  have hTransports := (Bool.and_eq_true_iff.mp hOrder.1).2
  have flatPerm : (group.positions.map Step.term).Perm group.raw := by
    have ordered := congrArg (List.map Prod.fst) (beq_iff_eq.mp hOrder.2)
    rw [List.zipIdx_map_fst] at ordered
    simp only [GroupMap.ordered, List.map_map, Function.comp_def] at ordered
    rw [← ordered]
    exact ((radixSortBy_perm Step.position _ _).symm.map Step.term)
  have valuesPerm := (flatPerm.map (fun t => t.value value)).sum_eq
  have hcell :
      group.orbit.evaluate (group.mass value) (group.moment value) =
        (group.positions.map fun s => s.term.value value).sum := by
    change (stepCoefficients group.constant).sum * value ⟨group.mask, []⟩ +
      evaluateMoments (group.moments.map fun c => stepCoefficients c.positions)
          (fun j => value ⟨group.mask, (group.moments[j]?.getD default).representative⟩) =
        (group.positions.map fun s => s.term.value value).sum
    rw [termValues_sum group value group.constant [] (fun s hs =>
      group.cell_term value symmetric hTransports [] s
        (List.all_eq_true.mp hConst.2 s hs))]
    rw [evaluateMoments_cells group value symmetric hTransports group.moments h.2]
    simp [GroupMap.positions]
  exact hcell.trans (by simpa only [GroupMap.rawValue, List.map_map, Function.comp_def] using valuesPerm)

def groupMass (groups : List GroupMap) (value : MomentFunction) (i : Nat) : Real :=
  ((groups[i]?).map fun g => g.mass value).getD 0

def groupMoment (groups : List GroupMap) (value : MomentFunction) (i j : Nat) : Real :=
  ((groups[i]?).map fun g => g.moment value j).getD 0

theorem evaluateGroups_eq_rawValue (groups : List GroupMap) (accepted : groups.all GroupMap.check = true)
    (value : MomentFunction) (symmetric : Invariant value) :
    evaluateGroups (groups.map GroupMap.orbit) (groupMass groups value) (groupMoment groups value) =
      (groups.map fun g => g.rawValue value).sum := by
  induction groups with
  | nil => rfl
  | cons head rest ih =>
    have h := Bool.and_eq_true_iff.mp accepted
    simp only [List.map_cons, evaluateGroups, groupMass,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some,
      List.sum_cons]
    have ht := head.evaluate_eq_rawValue h.1 value symmetric
    have hr := ih h.2
    exact congrArg₂ (· + ·) ht hr

def Box (value : MomentFunction) : Prop :=
  ∀ (mask : Nat) (monomial : Monomial),
    0 ≤ value ⟨mask, monomial⟩ ∧ value ⟨mask, monomial⟩ ≤ value ⟨mask, []⟩

theorem groupMass_nonnegative (groups : List GroupMap) (value : MomentFunction)
    (box : Box value) (i : Nat) : 0 ≤ groupMass groups value i := by
  cases h : groups[i]? with
  | none => simp [groupMass, h]
  | some group => simpa [groupMass, h, GroupMap.mass] using (box group.mask []).1

theorem groupMoment_box (groups : List GroupMap) (value : MomentFunction)
    (box : Box value) (i j : Nat) :
    0 ≤ groupMoment groups value i j ∧ groupMoment groups value i j ≤ groupMass groups value i := by
  cases h : groups[i]? with
  | none => simp [groupMoment, groupMass, h]
  | some group =>
    simpa [groupMoment, groupMass, h, GroupMap.mass, GroupMap.moment] using
      box group.mask (group.moments[j]?.getD default).representative

theorem sumMass_eq (groups : List GroupMap) (value : MomentFunction) :
    sumMass (groups.map GroupMap.orbit) (groupMass groups value) =
      (groups.map fun g => g.mass value).sum := by
  induction groups with
  | nil => rfl
  | cons group tail ih =>
    exact congrArg (group.mass value + ·) ih

/-- Acceptance of every transport and strictly positive residuals give
a strict bound for the raw evaluated coefficients. -/
theorem rawValue_positive (groups : List GroupMap)
    (accepted : groups.all GroupMap.check = true)
    (residuals : (groups.map GroupMap.orbit).all OrbitGroup.check = true)
    (value : MomentFunction) (invariant : Invariant value) (box : Box value)
    (positiveMass : 0 < (groups.map fun g => g.mass value).sum) :
    0 < (groups.map fun g => g.rawValue value).sum := by
  have lower := evaluateGroups_lower (groups.map GroupMap.orbit) (groupMass groups value)
    (groupMoment groups value) residuals (groupMass_nonnegative groups value box)
    (groupMoment_box groups value box)
  rw [sumMass_eq, evaluateGroups_eq_rawValue groups accepted value invariant] at lower
  exact positiveMass.trans_le lower

theorem GroupMap.rawValue_eq_sources (group : GroupMap) (value : MomentFunction) :
    group.rawValue value = (group.sources.map fun g => g.rawValue value).sum := by
  simp only [GroupMap.rawValue, GroupMap.raw]
  generalize group.sources = sources
  induction sources with
  | nil => rfl
  | cons hd tail ih => simpa only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, RawHost.rawValue] using congrArg (hd.rawValue value + ·) ih

theorem sum_group_sources (groups : List GroupMap) (value : MomentFunction) :
    (groups.map fun g => g.rawValue value).sum =
      ((groups.flatMap GroupMap.sources).map fun g => g.rawValue value).sum := by
  induction groups with
  | nil => rfl
  | cons hd tail ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
    rw [GroupMap.rawValue_eq_sources, ih]

theorem sources_perm {groups : List GroupMap} {sources : Array RawHost} {permutation : List Nat}
    (hperm : permutation.Perm (List.range sources.size))
    (hgrouping : groups.flatMap GroupMap.sources =
      permutation.map (fun i => sources[i]?.getD default)) :
    (groups.flatMap GroupMap.sources).Perm sources.toList := by
  rw [hgrouping, ← map_range_getD sources]
  exact hperm.map _

end Jacobson.Certificate.Orbits

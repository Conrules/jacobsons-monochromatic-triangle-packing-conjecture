import Jacobson.CertificateRootedBounds
import Jacobson.CertificateMaskFeasible

/-! Compress a full sum over the six-vertex poses using checked symmetries
of the rooted state tables. The right-coset coverage is a finite list permutation. -/
namespace Jacobson.Certificate.RootNumerics.PoseCompression

/-- Composition of edge maps, with the inner map applied first. -/
def compose (outer inner : Array Nat) : Array Nat :=
  inner.map (fun e => outer[e]?.getD 0)

def Fits (outer inner : Array Nat) : Prop :=
  ∀ e ∈ inner.toList, e < outer.size

def Valid (edges : Array Nat) : Prop :=
  edges.size = 15 ∧ ∀ e ∈ edges.toList, e < 15

def checkValid (edges : Array Nat) : Bool :=
  (edges.size == 15) && edges.toList.all (fun e => decide (e < 15))

theorem valid_of_check {edges : Array Nat} (h : checkValid edges = true) : Valid edges := by
  unfold checkValid at h
  obtain ⟨size, inRange⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨beq_iff_eq.mp size, fun e mem => of_decide_eq_true (List.all_eq_true.mp inRange e mem)⟩

theorem fits_of_valid {outer inner : Array Nat} (hOuter : Valid outer) (hInner : Valid inner) :
    Fits outer inner := by
  intro e mem
  rw [hOuter.1]
  exact hInner.2 e mem

theorem compose_lookup (outer inner : Array Nat) (e : Nat) (inside : e < inner.size) :
    (compose outer inner)[e]?.getD 0 = outer[inner[e]?.getD 0]?.getD 0 := by
  simp only [compose, Array.getElem?_map, Array.getElem?_eq_getElem inside,
    Option.map_some, Option.getD_some]

theorem valid_compose {outer inner : Array Nat} (hOuter : Valid outer) (hInner : Valid inner) :
    Valid (compose outer inner) := by
  refine ⟨by simpa only [compose, Array.size_map] using hInner.1, ?_⟩
  intro edge member
  simp only [compose, Array.toList_map] at member
  obtain ⟨i, present, rfl⟩ := List.mem_map.mp member
  have inside := fits_of_valid hOuter hInner i present
  rw [Array.getElem?_eq_getElem inside, Option.getD_some]
  exact hOuter.2 _ (Array.getElem_mem_toList inside)

theorem extract_compose (mask : Nat) (outer inner : Array Nat) (fits : Fits outer inner) :
    extract mask (compose outer inner).toList =
      extract (extract mask outer.toList) inner.toList := by
  change Cost.extractMask mask (compose outer inner).toList =
    Cost.extractMask (Cost.extractMask mask outer.toList) inner.toList
  rw [Flags.extractMask_eq_encodeBits mask (compose outer inner).toList,
    Flags.extractMask_eq_encodeBits (Cost.extractMask mask outer.toList) inner.toList]
  simp only [compose, Array.toList_map, List.map_map, Function.comp_def]
  apply congrArg Sampling.encodeBits
  apply List.map_congr_left
  intro e mem
  have inside := fits e mem
  have pick : outer.toList[e]? = some (outer[e]?.getD 0) := by
    simp only [Array.getElem?_toList, Array.getElem?_eq_getElem inside, Option.getD_some]
  exact (Flags.extractMask_bit mask outer.toList e _ pick).symm

theorem relabel_value (edges : Array Nat) (p : Polynomial) (w : Nat → ℝ) :
    polynomialValue w (relabel edges p) =
      polynomialValue (fun e => w (edges[e]?.getD 0)) p := by
  let t : Orbits.Transport := ⟨0, 0, [], edges, false⟩
  have h : relabel edges p = Flags.relabelPolynomial t p := by
    simp only [relabel, Flags.relabelPolynomial, Orbits.Transport.relabelMonomial,
      Flags.sortEdges_eq, t]
  rw [h]
  exact Flags.relabelPolynomial_value t p w

def SupportedEdges (p : Polynomial) (size : Nat) : Prop :=
  ∀ term ∈ p, ∀ e ∈ term.1, e < size

def SupportedTables (tables : List StateTable) (size : Nat) : Prop :=
  ∀ mask, SupportedEdges (tableOriented tables mask) size

theorem supportedTables_of_bounded (tables : List StateTable) (limit : Int)
    (nonnegative : 0 ≤ limit) (checked : tablesBounded tables limit = true) :
    SupportedTables tables 15 := by
  intro mask term term_mem e edge_mem
  obtain ⟨table, table_mem, local_mem⟩ := List.mem_flatMap.mp term_mem
  have hb := table.bound_at limit nonnegative (List.all_eq_true.mp checked table table_mem) mask
  have shape := List.all_eq_true.mp hb.1 term local_mem
  exact ((validMonomial_iff term.1).mp shape).2 e edge_mem

theorem relabel_compose_value (outer inner : Array Nat) (p : Polynomial) (w : Nat → ℝ)
    (supported : SupportedEdges p inner.size) :
    polynomialValue w (relabel (compose outer inner) p) =
      polynomialValue w (relabel outer (relabel inner p)) := by
  simp only [relabel_value]
  apply Flags.polynomialValue_agree_on
  intro term member e occurrence
  rw [compose_lookup outer inner e (supported term member e occurrence)]

/-- Transporting a local table polynomial by the supplied edge map leaves
its value unchanged when the local host mask is pulled back by the same map. -/
def Symmetric (tables : List StateTable) (inner : Array Nat) : Prop :=
  ∀ mask weight,
    polynomialValue weight (relabel inner (tableOriented tables (extract mask inner.toList))) =
      polynomialValue weight (tableOriented tables mask)

theorem symmetric_of_tables (tables : List StateTable) (inner : Array Nat)
    (checked : ∀ t ∈ tables, ∀ mask weight,
      polynomialValue weight (relabel inner (t.atMask (extract mask inner.toList))) =
        polynomialValue weight (t.atMask mask)) :
    Symmetric tables inner := by
  intro mask weight
  simp only [tableOriented, relabel_value, polynomialValue_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t mem
  simpa only [relabel_value] using checked t mem mask weight

theorem atPose_compose_value (tables : List StateTable) (outer inner : Array Nat) (mask : Nat)
    (weight : Nat → ℝ) (fits : Fits outer inner) (invariant : Symmetric tables inner)
    (supported : SupportedTables tables inner.size) :
    polynomialValue weight (tableAtPose tables mask (compose outer inner)) =
      polynomialValue weight (tableAtPose tables mask outer) := by
  simp only [tableAtPose, extract_compose _ _ _ fits]
  rw [relabel_compose_value outer inner
    (tableOriented tables (extract (extract mask outer.toList) inner.toList))
    weight (supported _)]
  simpa only [relabel_value] using
    invariant (extract mask outer.toList) (fun e => weight (outer[e]?.getD 0))

theorem symmetric_compose (tables : List StateTable) {outer inner : Array Nat}
    (hOuter : Valid outer) (hInner : Valid inner) (invOuter : Symmetric tables outer)
    (invInner : Symmetric tables inner) (supported : SupportedTables tables 15) :
    Symmetric tables (compose outer inner) := by
  intro mask weight
  change polynomialValue weight (tableAtPose tables mask (compose outer inner)) =
    polynomialValue weight (tableOriented tables mask)
  exact (atPose_compose_value tables outer inner mask weight (fits_of_valid hOuter hInner)
    invInner (by simpa only [hInner.1] using supported)).trans (invOuter mask weight)

/-- Nonempty compositions of explicitly checked generators. For the
attachment subgroups, a squared transposition also represents the identity. -/
inductive Generated (generators : List (Array Nat)) : Array Nat → Prop where
  | generator {p : Array Nat} : p ∈ generators → Generated generators p
  | composition {outer inner : Array Nat} : Generated generators outer →
      Generated generators inner → Generated generators (compose outer inner)

theorem Generated.foldl_compose {generators : List (Array Nat)} {first : Array Nat}
    (initial : Generated generators first) (rest : List (Array Nat))
    (present : ∀ p ∈ rest, p ∈ generators) :
    Generated generators (rest.foldl compose first) := by
  induction rest generalizing first with
  | nil => exact initial
  | cons p tail ih =>
      apply ih (initial.composition (.generator (present p List.mem_cons_self)))
      exact fun q mem => present q (List.mem_cons_of_mem _ mem)

theorem generated_valid_symmetric {generators : List (Array Nat)} {p : Array Nat}
    (tables : List StateTable) (supported : SupportedTables tables 15)
    (certified : ∀ g ∈ generators, Valid g ∧ Symmetric tables g)
    (generated : Generated generators p) : Valid p ∧ Symmetric tables p := by
  induction generated with
  | generator present => exact certified _ present
  | composition _ _ hOuter hInner =>
      exact ⟨valid_compose hOuter.1 hInner.1,
        symmetric_compose tables hOuter.1 hInner.1 hOuter.2 hInner.2 supported⟩

theorem tableAtPose_append_value (a b : List StateTable) (mask : Nat) (pose : Array Nat)
    (weight : Nat → ℝ) :
    polynomialValue weight (tableAtPose (a ++ b) mask pose) =
      polynomialValue weight (tableAtPose a mask pose) +
        polynomialValue weight (tableAtPose b mask pose) := by
  simp only [tableAtPose, relabel_value, tableOriented, List.flatMap_append, polynomialValue_append]

theorem pose_sum_append_value (a b : List StateTable) (poses : List (Array Nat)) (mask : Nat)
    (weight : Nat → ℝ) :
    polynomialValue weight (poses.flatMap (tableAtPose (a ++ b) mask)) =
      polynomialValue weight (poses.flatMap (tableAtPose a mask)) +
        polynomialValue weight (poses.flatMap (tableAtPose b mask)) := by
  induction poses with
  | nil => simp
  | cons _ _ ih =>
      simp only [List.flatMap_cons, polynomialValue_append, tableAtPose_append_value, ih] <;> ring

private theorem sum_const_map {A : Type} (L : List A) (c : ℝ) :
    (L.map fun _ => c).sum = (L.length : ℝ) * c := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one, ih, add_mul, one_mul] <;> ring

private theorem sum_map_flatMap {A B : Type} (L : List A) (block : A → List B) (f : B → ℝ) :
    ((L.flatMap block).map f).sum = (L.map fun a => ((block a).map f).sum).sum := by
  induction L with
  | nil => rfl
  | cons _ _ ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, ih]

/-- Each checked orbit contributes its representative value multiplied by
the length of the subgroup list. Coverage retains the correct multiplicities. -/
theorem pose_sum_eq (tables : List StateTable) (representatives subgroup : List (Array Nat))
    (covered : (representatives.flatMap fun p => subgroup.map (compose p)).Perm Flags.poseEdges)
    (rep_valid : ∀ p ∈ representatives, Valid p) (move_valid : ∀ h ∈ subgroup, Valid h)
    (invariants : ∀ h ∈ subgroup, Symmetric tables h) (supported : SupportedTables tables 15)
    (mask : Nat) (weight : Nat → ℝ) :
    polynomialValue weight (Flags.poseEdges.flatMap (tableAtPose tables mask)) =
      (subgroup.length : ℝ) *
        (representatives.map fun p => polynomialValue weight (tableAtPose tables mask p)).sum := by
  let f (p : Array Nat) := polynomialValue weight (tableAtPose tables mask p)
  rw [polynomialValue_flatMap]
  change (Flags.poseEdges.map f).sum = (subgroup.length : ℝ) * (representatives.map f).sum
  rw [← (covered.map f).sum_eq, sum_map_flatMap]
  have orbit (p : Array Nat) (inReps : p ∈ representatives) :
      ((subgroup.map (compose p)).map f).sum = (subgroup.length : ℝ) * f p := by
    rw [List.map_map]
    have h : subgroup.map (f ∘ compose p) = subgroup.map (fun _ => f p) := by
      apply List.map_congr_left
      intro q inGroup
      have legal := move_valid q inGroup
      exact atPose_compose_value tables p q mask weight (fits_of_valid (rep_valid p inReps) legal)
        (invariants q inGroup) (by simpa only [legal.1] using supported)
    rw [h, sum_const_map]
  rw [List.map_congr_left (fun p inReps => orbit p inReps), List.sum_map_mul_left]

#print axioms pose_sum_eq

end Jacobson.Certificate.RootNumerics.PoseCompression

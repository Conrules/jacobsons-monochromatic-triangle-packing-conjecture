
import Jacobson.CertificateRootedStateRaw
import Jacobson.CertificateRootedNumericsSemantics

namespace Jacobson.Certificate.RootNumerics

theorem extract_lt (mask : Nat) (edges : List Nat) : extract mask edges < 2^edges.length := by
  let step : Nat → Nat × Nat → Nat := fun acc (e,i) => acc+if mask.testBit e then 2^i else 0
  have loop (L : List Nat) (k a : Nat) (ha : a < 2^k) :
      (L.zipIdx k).foldl step a < 2^(k+L.length) := by
    induction L generalizing k a with
    | nil => simpa using ha
    | cons e rest ih =>
      simp only [List.zipIdx_cons,List.foldl_cons,List.length_cons]
      have hb : step a (e,k) < 2^(k+1) := by
        simp only [step,Nat.pow_succ]
        split <;> omega
      simpa only [Nat.add_assoc,Nat.add_comm 1 rest.length] using ih (k+1) (step a (e,k)) hb
  simpa only [extract,Nat.zero_add] using loop edges 0 0 (by decide)

def Group.Shape (g : Group) : Prop :=
  ∀ f ∈ g.families, f.1.layout = g.layout ∧ f.1.rootMask = g.rootMask

def StateWindow.ValuesCorrect (w : StateWindow) (g : Group) (entry : Entry) : Prop :=
  ∀ i < w.rows.size, ∀ j < 2^g.layout.right.length, ∀ weight,
    polynomialValue weight (w.atOffset i j) =
      polynomialValue weight (g.atCodes entry (w.first+i) j)

def StateTable.Correct (t : StateTable) (g : Group) (entry : Entry) : Prop :=
  t.layout = g.layout ∧ t.rootMask = g.rootMask ∧
    ∀ l < 2^g.layout.left.length, ∀ r < 2^g.layout.right.length, ∀ weight,
      polynomialValue weight (t.atCodes l r) = polynomialValue weight (g.atCodes entry l r)

theorem StateWindow.values_of_normalized (g : Group) (w : StateWindow) (entry : Entry)
    (h : checkStateWindow g w entry = true) : w.ValuesCorrect g entry := by
  intro i hi j hj weight
  have hrow := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  have hEq := beq_iff_eq.mp (List.all_eq_true.mp hrow j (List.mem_range.mpr hj))
  rw [hEq,normalize_value]

theorem StateWindow.values_of_raw (g : Group) (w : StateWindow) (entry : Entry)
    (h : checkStateWindowRaw g w entry = true) : w.ValuesCorrect g entry := by
  intro i hi j hj weight
  have hrow := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  have hEq := beq_iff_eq.mp (List.all_eq_true.mp hrow j (List.mem_range.mpr hj))
  rw [hEq]

theorem StateTable.correct_of_window_values (t : StateTable) (g : Group) (entry : Entry)
    (hlayout : t.layout = g.layout) (hroot : t.rootMask = g.rootMask)
    (hcovered : t.checkCoverage = true)
    (checks : ∀ w ∈ t.windows, w.ValuesCorrect g entry) :
    t.Correct g entry := by
  refine ⟨hlayout,hroot,?_⟩
  intro l hl r hr weight
  have hl' : l < 2^t.layout.left.length := by simpa only [hlayout] using hl
  have hfound := List.all_eq_true.mp hcovered l (List.mem_range.mpr hl')
  cases he : t.windows.find? (fun w => w.covers l) with
  | none => simp only [he,Option.isSome_none,Bool.false_eq_true] at hfound
  | some w =>
    have hm : w ∈ t.windows := List.mem_of_find?_eq_some he
    have hc : w.covers l = true := List.find?_some (p := fun w : StateWindow => w.covers l) he
    have hb : w.first ≤ l ∧ l < w.first+w.rows.size := of_decide_eq_true hc
    have hoff : l-w.first < w.rows.size := by omega
    have hEq := checks w hm (l-w.first) hoff r hr weight
    simp only [StateTable.atCodes,he]
    simpa only [Nat.add_sub_of_le hb.1] using hEq

theorem polynomialValue_flatMap {A : Type} (w : Nat → Real) (L : List A)
    (f : A → Polynomial) :
    polynomialValue w (L.flatMap f) = (L.map fun a => polynomialValue w (f a)).sum := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons,polynomialValue_append,ih,List.map_cons,List.sum_cons]

private theorem familyCodes_eq {g : Group} {f : Family} {j : Nat}
    (hf : (f,j) ∈ g.families) (hg : g.Shape) (entry : Entry) (mask : Nat) :
    f.oriented (entry j) mask =
      f.orientAt (entry j) (extract mask g.layout.root) (extract mask g.layout.left)
        (extract mask g.layout.right) := by
  have h := (hg (f,j) hf).1
  unfold Family.layout at h
  simp only [Family.oriented,← congrArg Layout.root h,← congrArg Layout.left h,
    ← congrArg Layout.right h]

theorem StateTable.atMask_value (t : StateTable) (g : Group) (entry : Entry)
    (shape : g.Shape) (correct : t.Correct g entry) (mask : Nat) (weight : Nat → Real) :
    polynomialValue weight (t.atMask mask) =
      polynomialValue weight (g.families.flatMap (fun (f,j) => f.oriented (entry j) mask)) := by
  unfold StateTable.atMask
  rw [correct.1,correct.2.1]
  by_cases h : extract mask g.layout.root = g.rootMask
  · simp only [h,beq_self_eq_true,if_true]
    rw [correct.2.2 _ (extract_lt _ _) _ (extract_lt _ _)]
    congr 1
    unfold Group.atCodes
    apply List.flatMap_congr
    rintro ⟨f,j⟩ hf
    rw [← h]
    exact (familyCodes_eq hf shape entry mask).symm
  · simp only [beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,if_false]
    have he :
        g.families.flatMap (fun (f,j) => f.oriented (entry j) mask) = [] := by
      calc
        _ = g.families.flatMap (fun _ => []) := by
          apply List.flatMap_congr
          rintro ⟨f,j⟩ hf
          change f.oriented (entry j) mask = []
          rw [familyCodes_eq hf shape entry mask]
          have hroot : f.rootMask = g.rootMask := (shape (f,j) hf).2
          simp only [Family.orientAt,hroot,beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,if_false]
        _ = [] := by simp
    rw [he]

theorem tableOriented_value (data : List Family) (groups : List Group) (tables : List StateTable)
    (entry : Entry) (coverage : (groups.flatMap Group.families).Perm data.zipIdx)
    (checked : List.Forall₂ (fun g t => g.Shape ∧ t.Correct g entry) groups tables)
    (mask : Nat) (weight : Nat → Real) :
    polynomialValue weight (tableOriented tables mask) =
      polynomialValue weight (oriented data entry mask) := by
  have he (G : List Group) (T : List StateTable)
      (h : List.Forall₂ (fun g t => g.Shape ∧ t.Correct g entry) G T) :
      polynomialValue weight (T.flatMap (fun t => t.atMask mask)) =
        polynomialValue weight ((G.flatMap Group.families).flatMap (fun (f,j) =>
          f.oriented (entry j) mask)) := by
    induction h with
    | nil => rfl
    | @cons g t G T hhead htail ih =>
      simp only [List.flatMap_cons,List.flatMap_append,polynomialValue_append,ih,
        StateTable.atMask_value t g entry hhead.1 hhead.2]
  rw [tableOriented,he groups tables checked,oriented,polynomialValue_flatMap,
    polynomialValue_flatMap]
  exact (coverage.map _).sum_eq

theorem tableAtPose_value (data : List Family) (groups : List Group) (tables : List StateTable)
    (entry : Entry) (coverage : (groups.flatMap Group.families).Perm data.zipIdx)
    (checked : List.Forall₂ (fun g t => g.Shape ∧ t.Correct g entry) groups tables)
    (mask : Nat) (e : Array Nat) (weight : Nat → Real) :
    polynomialValue weight (tableAtPose tables mask e) =
      polynomialValue weight (atPose data entry mask e) := by
  have hRelabel (p : Polynomial) :
      polynomialValue weight (relabel e p) =
        polynomialValue (fun i => weight (e[i]?.getD 0)) p := by
    conv_lhs => rw [show relabel e p = Flags.relabelPolynomial
      (⟨0,0,[],e,false⟩ : Orbits.Transport) p by
      simp only [relabel,Flags.relabelPolynomial,Orbits.Transport.relabelMonomial,
        Flags.sortEdges_eq]]
    exact Flags.relabelPolynomial_value _ _ _
  simp only [tableAtPose,atPose,hRelabel]
  exact tableOriented_value data groups tables entry coverage checked _ _

theorem tableChunk_value (data : List Family) (groups : List Group) (tables : List StateTable)
    (entry : Entry) (coverage : (groups.flatMap Group.families).Perm data.zipIdx)
    (checked : List.Forall₂ (fun g t => g.Shape ∧ t.Correct g entry) groups tables)
    (mask : Nat) (edges : List (Array Nat)) (weight : Nat → Real) :
    polynomialValue weight (tableChunk tables mask edges) =
      (edges.map fun e => polynomialValue weight (atPose data entry mask e)).sum := by
  simp only [tableChunk,normalize_value,polynomialValue_flatMap,
    tableAtPose_value data groups tables entry coverage checked]

end Jacobson.Certificate.RootNumerics





import Jacobson.CertificateRootedStateSemantics
import Jacobson.CertificatePackedPolynomial

/-! A bound and shape check for each state is reusable in all permutations. -/
namespace Jacobson.Certificate.RootNumerics

open PackedPolynomial

private theorem decode_bounds (j : Nat) (hj : j < 241) :
    (slotMonomial j).length ≤ 2 ∧ ∀ i ∈ slotMonomial j, i < 15 := by
  unfold slotMonomial
  split
  · simp
  split
  · rename_i hzero hsmall
    simp only [List.length_cons,List.length_nil,Nat.zero_add,List.mem_singleton]
    exact ⟨by omega, fun i hi => by omega⟩
  · rename_i hzero hlarge
    simp only [List.length_cons,List.length_nil,Nat.zero_add,List.mem_cons,List.not_mem_nil,
      or_false]
    exact ⟨by omega, fun i hi => by rcases hi with h|h <;> omega⟩

theorem validMonomial_iff (m : List Nat) :
    legalMonomial m = true ↔ m.length ≤ 2 ∧ ∀ i ∈ m, i < 15 := by
  constructor
  · intro h
    obtain ⟨hs, hd⟩ := Bool.and_eq_true_iff.mp h
    rw [← (beq_iff_eq.mp hd : slotMonomial (slot m) = m)]
    exact decode_bounds _ (of_decide_eq_true hs)
  · rintro ⟨hlen, hedge⟩
    have mk (hslot : slot m < 241) (hdecode : slotMonomial (slot m) = m) :
        legalMonomial m = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true hslot,beq_iff_eq.mpr hdecode⟩
    apply mk
    · rcases m with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · decide
      · have ha := hedge a List.mem_cons_self
        change 1+a < 241
        omega
      · have ha := hedge a List.mem_cons_self
        have hb := hedge b (List.mem_cons_of_mem _ List.mem_cons_self)
        change 16+15*a+b < 241
        omega
      · simp only [List.length_cons] at hlen
        omega
    · rcases m with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · decide
      · have ha := hedge a List.mem_cons_self
        change slotMonomial (1+a) = [a]
        simp [slotMonomial,show 1+a < 16 by omega]
      · have ha := hedge a List.mem_cons_self
        have hb := hedge b (List.mem_cons_of_mem _ List.mem_cons_self)
        change slotMonomial (16+15*a+b) = [a,b]
        have hh : 16 + 15*a+b-16 = 15*a+b := by omega
        have hn : 16 + 15*a+b ≠ 0 := by omega
        have h16 : ¬ 16 + 15*a+b < 16 := by omega
        have hd : (15*a+b)/15 = a := by omega
        have hm : (15*a+b)%15 = b := by omega
        simp only [slotMonomial,if_neg hn,if_neg h16,hh,hd,hm]
      · simp only [List.length_cons] at hlen
        omega

def Bounded (p : Polynomial) (limit : Int) : Prop :=
  legal p = true ∧ coefficientNorm p ≤ limit

theorem bounded_nil (limit : Int) (nonneg : 0 ≤ limit) : Bounded [] limit := by
  exact ⟨rfl,nonneg⟩

theorem bounded_append {p q : Polynomial} {a b : Int}
    (hp : Bounded p a) (hq : Bounded q b) : Bounded (p++q) (a+b) := by
  refine ⟨?_,?_⟩
  · unfold legal
    rw [List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨hp.1,hq.1⟩
  · simpa only [coefficientNorm,List.map_append,List.sum_append] using add_le_add hp.2 hq.2

theorem bounded_flatMap {A : Type} (L : List A) (f : A → Polynomial) (limit : Int)
    (h : ∀ a ∈ L, Bounded (f a) limit) :
    Bounded (L.flatMap f) (L.length * limit) := by
  induction L with
  | nil => exact bounded_nil _ (by simp)
  | cons a rest ih =>
    have ht := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ha := h a List.mem_cons_self
    simpa only [List.flatMap_cons,List.length_cons,Nat.cast_add,Nat.cast_one, add_mul,
      one_mul,add_comm] using bounded_append ha ht

theorem bounded_relabel {p : Polynomial} {limit : Int} (e : Array Nat)
    (valid : ∀ i < 15, e[i]?.getD 0 < 15) (h : Bounded p limit) :
    Bounded (relabel e p) limit := by
  refine ⟨?_,?_⟩
  · unfold legal at *
    rw [relabel,List.all_map]
    apply List.all_eq_true.mpr
    intro t ht
    have hs := validMonomial_iff t.1 |>.mp (List.all_eq_true.mp h.1 t ht)
    apply (validMonomial_iff _).mpr
    simp only [Flags.sortEdges_eq]
    refine ⟨?_,?_⟩
    · rw [(sortMonomial_perm _).length_eq,List.length_map]
      exact hs.1
    · intro x hx
      have hm := (sortMonomial_perm _).mem_iff.mp hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
      exact valid i (hs.2 i hi)
  · simpa only [coefficientNorm,relabel, List.map_map,Function.comp_def] using h.2

def StateWindow.allBounded (w : StateWindow) (limit : Int) : Bool :=
  w.rows.toList.all fun row => row.toList.all fun p => legal p && decide (coefficientNorm p ≤ limit)

theorem StateWindow.bound_at (w : StateWindow) (limit : Int) (nonneg : 0 ≤ limit)
    (h : w.allBounded limit = true) (i j : Nat) : Bounded (w.atOffset i j) limit := by
  unfold StateWindow.atOffset
  cases hrow : w.rows[i]? with
  | none => exact bounded_nil _ nonneg
  | some row =>
    simp only [Option.getD_some]
    cases hp : row[j]? with
    | none => exact bounded_nil _ nonneg
    | some p =>
      simp only [Option.getD_some]
      have hrow' : row ∈ w.rows.toList := by
        apply List.mem_of_getElem?
        simpa using hrow
      have hp' : p ∈ row.toList := by
        apply List.mem_of_getElem?
        simpa using hp
      obtain ⟨valid,norm⟩ := Bool.and_eq_true_iff.mp
        (List.all_eq_true.mp (List.all_eq_true.mp h row hrow') p hp')
      exact ⟨valid, of_decide_eq_true norm⟩

def StateTable.allBounded (t : StateTable) (limit : Int) : Bool :=
  t.windows.all fun w => w.allBounded limit

theorem StateTable.bound_at (t : StateTable) (limit : Int) (nonneg : 0 ≤ limit)
    (h : t.allBounded limit = true) (mask : Nat) : Bounded (t.atMask mask) limit := by
  unfold StateTable.atMask
  split
  · unfold StateTable.atCodes
    split
    · exact bounded_nil _ nonneg
    · rename_i w hw
      exact w.bound_at limit nonneg
        (List.all_eq_true.mp h w (List.mem_of_find?_eq_some hw)) _ _
  · exact bounded_nil _ nonneg

def tablesBounded (tables : List StateTable) (limit : Int) : Bool :=
  tables.all fun t => t.allBounded limit

def goodPose (e : Array Nat) : Bool :=
  (List.range 15).all fun i => decide (e[i]?.getD 0 < 15)

theorem tableAtPose_bound (tables : List StateTable) (limit : Int) (nonneg : 0 ≤ limit)
    (bound : tablesBounded tables limit = true) (mask : Nat) (e : Array Nat)
    (he : goodPose e = true) :
    Bounded (tableAtPose tables mask e) (tables.length * limit) := by
  unfold tableAtPose tableOriented
  apply bounded_relabel
  · exact fun i hi => of_decide_eq_true (List.all_eq_true.mp he i (List.mem_range.mpr hi))
  · exact bounded_flatMap tables _ _ fun t ht =>
      t.bound_at limit nonneg (List.all_eq_true.mp bound t ht) _

theorem poseChunk_bound (tables : List StateTable) (limit : Int) (nonneg : 0 ≤ limit)
    (bound : tablesBounded tables limit = true) (mask : Nat) (poses : List (Array Nat))
    (valid : poses.all goodPose = true) :
    Bounded (poses.flatMap (tableAtPose tables mask)) (poses.length * (tables.length * limit)) :=
  bounded_flatMap poses _ _ fun e he =>
    tableAtPose_bound tables limit nonneg bound mask e (List.all_eq_true.mp valid e he)

end Jacobson.Certificate.RootNumerics




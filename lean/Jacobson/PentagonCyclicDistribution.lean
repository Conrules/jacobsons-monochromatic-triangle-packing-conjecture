import Jacobson.PentagonCyclicLoads
import Jacobson.PentagonAllocation
import Jacobson.Statement
import Mathlib.Tactic

/-! Finite auxiliary-point weights and the exact contribution of all
internal-edge/auxiliary-point pairs to a prescribed cross edge. -/
namespace Jacobson.Pentagon
open scoped BigOperators
noncomputable section

def cyclicAuxiliaryWeight {A : Type*} (degree : A → ℝ)
    (size density share : ℝ) (a : A) : ℝ :=
  (share/size)*(1+(109/200 : ℝ)*(density-degree a))

theorem cyclicAuxiliaryWeight_total
    {A : Type*} [Fintype A] (degree : A → ℝ) (size density share : ℝ)
    (hsize : size ≠ 0) (hcard : (Fintype.card A : ℝ) = size)
    (hmean : (∑ a, degree a) = size*density) :
    (∑ a, cyclicAuxiliaryWeight degree size density share a) = share := by
  exact biased_distribution_total degree size density share (109/200)
    hsize hcard hmean

theorem cyclicAuxiliaryWeight_nonnegative
    {A : Type*} (degree : A → ℝ) (size density share : ℝ)
    (hsize : 0 < size) (hdensity : 0 ≤ density) (hshare : 0 ≤ share)
    (hdegree : ∀ a, degree a ≤ 1) (a : A) :
    0 ≤ cyclicAuxiliaryWeight degree size density share a := by
  apply mul_nonneg (div_nonneg hshare hsize.le)
  exact biased_auxiliary_weight_nonnegative (degree a) density (109/200)
    (hdegree a) hdensity (by norm_num) (by norm_num)

def normalizedIncidenceDegree {E A : Type*} [Fintype E]
    (size : ℝ) (incident : E → A → Prop)
    [∀ e a, Decidable (incident e a)] (a : A) : ℝ :=
  (∑ e, if incident e a then (1 : ℝ) else 0)/size

theorem normalizedIncidenceDegree_nonnegative
    {E A : Type*} [Fintype E]
    (size : ℝ) (hsize : 0 < size) (incident : E → A → Prop)
    [∀ e a, Decidable (incident e a)] (a : A) :
    0 ≤ normalizedIncidenceDegree size incident a := by
  apply div_nonneg _ hsize.le
  exact Finset.sum_nonneg (fun e _ => by split_ifs <;> norm_num)

/-- For ordinary internal edges the two-endpoint hypothesis is exactly
the cardinality-two assertion; it supplies the required degree average. -/
theorem normalizedIncidenceDegree_mean
    {E A : Type*} [Fintype E] [Fintype A]
    (size : ℝ) (hsize : size ≠ 0) (incident : E → A → Prop)
    [∀ e a, Decidable (incident e a)]
    (hendpoints : ∀ e, (∑ a, if incident e a then (1 : ℝ) else 0) = 2) :
    (∑ a, normalizedIncidenceDegree size incident a) =
      size*(2*(Fintype.card E : ℝ)/size^2) := by
  unfold normalizedIncidenceDegree
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [hendpoints]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hsize]
  <;> ring

theorem internal_edge_has_two_incident_vertices
    {A : Type*} [Fintype A] [DecidableEq A] (e : Edge A) :
    (∑ a, if a ∈ e.val then (1 : ℝ) else 0) = 2 := by
  rw [← Finset.sum_filter]
  have hs : Finset.univ.filter (fun a => a ∈ e.val) = e.val := by
    ext a
    simp
  rw [hs]
  simp [e.property]

theorem internal_edge_degree_mean
    {A : Type*} [Fintype A] [DecidableEq A]
    (edges : Finset (Edge A)) (size : ℝ) (hsize : size ≠ 0) :
    (∑ a, normalizedIncidenceDegree size
      (fun (e : edges) a => a ∈ e.val.val) a) =
      size*(2*(edges.card : ℝ)/size^2) := by
  have h := normalizedIncidenceDegree_mean size hsize
    (fun (e : edges) a => a ∈ e.val.val)
    (fun e => internal_edge_has_two_incident_vertices e.val)
  simpa using h

/-- The indicator includes both the internal-edge endpoint and equality
of the auxiliary point to the specified opposite endpoint. Thus the
left side is the actual raw candidate-family incidence sum. -/
theorem cyclic_directed_candidate_cross_load
    {E A B : Type*} [Fintype E] [Fintype B] [DecidableEq B]
    (incident : E → A → Prop) [∀ e a, Decidable (incident e a)]
    (otherDegree : B → ℝ) (size otherSize density share : ℝ)
    (hsize : size ≠ 0) (hotherSize : otherSize ≠ 0) (a : A) (b : B) :
    (∑ e, ∑ c, if incident e a ∧ c = b then
        cyclicAuxiliaryWeight otherDegree otherSize density share c else 0) =
      (size/otherSize)*share*normalizedIncidenceDegree size incident a*
        (1+(109/200 : ℝ)*(density-otherDegree b)) := by
  classical
  have hcollapse :
      (∑ e, ∑ c, if incident e a ∧ c = b then
        cyclicAuxiliaryWeight otherDegree otherSize density share c else 0) =
      ∑ e, if incident e a then
        cyclicAuxiliaryWeight otherDegree otherSize density share b else 0 := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : incident e a <;> simp [he]
  rw [hcollapse]
  have hfactor :
      (∑ e, if incident e a then
        cyclicAuxiliaryWeight otherDegree otherSize density share b else 0) =
      (∑ e, if incident e a then (1 : ℝ) else 0)*
        cyclicAuxiliaryWeight otherDegree otherSize density share b := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : incident e a <;> simp [he]
  rw [hfactor]
  dsimp [cyclicAuxiliaryWeight,normalizedIncidenceDegree]
  field_simp [hsize,hotherSize]
  <;> ring

/-- A simultaneous finite-family construction for all five adjacent
part pairs. The load is a double sum over actual internal-edge indices
and auxiliary vertices, rather than an assumed numerical bound. -/
theorem cyclic_finite_candidate_families
    (V E : Fin 5 → Type*)
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (E i)]
    (incident : ∀ i, E i → V i → Prop)
    [∀ i e a, Decidable (incident i e a)]
    (size p : Fin 5 → ℝ) (hsize : ∀ i, 0 < size i)
    (hcard : ∀ i, (Fintype.card (V i) : ℝ) = size i)
    (hmean : ∀ i, (∑ a, normalizedIncidenceDegree (size i) (incident i) a) = size i*p i)
    (hdegree : ∀ i a, normalizedIncidenceDegree (size i) (incident i) a ≤ 1)
    (hcap : (∑ i, p i) ≤ (11/4 : ℝ))
    (R : ℝ) (hR : 0 ≤ R)
    (hratio : ∀ i, size i/size (i+1) ≤ R ∧ size (i+1)/size i ≤ R) :
    ∃ t : Fin 5 → ℝ, (∀ i, 0 < t i ∧ t i < 1) ∧
      (∀ i,
        (∑ a : V (i-1), cyclicAuxiliaryWeight
          (normalizedIncidenceDegree (size (i-1)) (incident (i-1)))
          (size (i-1)) (p (i-1)) (1-t i) a)+
        (∑ b : V (i+1), cyclicAuxiliaryWeight
          (normalizedIncidenceDegree (size (i+1)) (incident (i+1)))
          (size (i+1)) (p (i+1)) (t i) b) = 1) ∧
      ∀ i (a : V i) (b : V (i+1)),
        (∑ e : E i, ∑ c : V (i+1), if incident i e a ∧ c = b then
          cyclicAuxiliaryWeight
            (normalizedIncidenceDegree (size (i+1)) (incident (i+1)))
            (size (i+1)) (p (i+1)) (t i) c else 0)+
        (∑ e : E (i+1), ∑ c : V i, if incident (i+1) e b ∧ c = a then
          cyclicAuxiliaryWeight (normalizedIncidenceDegree (size i) (incident i))
            (size i) (p i) (1-t (i+1)) c else 0) ≤ R*(773/1000 : ℝ) := by
  have hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := by
    intro i
    have hpos : 0 ≤ ∑ a, normalizedIncidenceDegree (size i) (incident i) a :=
      Finset.sum_nonneg (fun a _ =>
        normalizedIncidenceDegree_nonnegative (size i) (hsize i) (incident i) a)
    have hupper : (∑ a, normalizedIncidenceDegree (size i) (incident i) a) ≤ size i := by
      calc
        _ ≤ ∑ _a : V i, (1 : ℝ) := Finset.sum_le_sum (fun a _ => hdegree i a)
        _ = size i := by simpa using hcard i
    rw [hmean i] at hpos hupper
    refine ⟨nonneg_of_mul_nonneg_right hpos (hsize i),?_⟩
    exact (mul_le_mul_iff_right₀ (hsize i)).mp (by nlinarith only [hupper])
  obtain ⟨t,ht,hload⟩ := beta773_unequal_cross_load_all_densities p hp hcap R hR
  refine ⟨t,ht,?_,?_⟩
  · intro i
    rw [cyclicAuxiliaryWeight_total _ _ _ _ (ne_of_gt (hsize (i-1)))
      (hcard (i-1)) (hmean (i-1))]
    rw [cyclicAuxiliaryWeight_total _ _ _ _ (ne_of_gt (hsize (i+1)))
      (hcard (i+1)) (hmean (i+1))]
    ring
  · intro i a b
    rw [cyclic_directed_candidate_cross_load (incident i)
      (normalizedIncidenceDegree (size (i+1)) (incident (i+1)))
      (size i) (size (i+1)) (p (i+1)) (t i)
      (ne_of_gt (hsize i)) (ne_of_gt (hsize (i+1))) a b]
    rw [cyclic_directed_candidate_cross_load (incident (i+1))
      (normalizedIncidenceDegree (size i) (incident i))
      (size (i+1)) (size i) (p i) (1-t (i+1))
      (ne_of_gt (hsize (i+1))) (ne_of_gt (hsize i)) b a]
    have h := hload i
      (normalizedIncidenceDegree (size i) (incident i) a)
      (normalizedIncidenceDegree (size (i+1)) (incident (i+1)) b)
      (size i/size (i+1)) (size (i+1)/size i)
      (normalizedIncidenceDegree_nonnegative (size i) (hsize i) (incident i) a) (hdegree i a)
      (normalizedIncidenceDegree_nonnegative (size (i+1)) (hsize (i+1)) (incident (i+1)) b)
      (hdegree (i+1) b)
      (hratio i).1 (hratio i).2
    convert h using 1 <;> ring

end
end Jacobson.Pentagon

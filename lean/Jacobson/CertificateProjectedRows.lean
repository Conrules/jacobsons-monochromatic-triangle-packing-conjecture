import Jacobson.CertificateWeightedProjectedData

/-! Group the exact projected constraint polynomials by their six-point color mask. -/
namespace Jacobson.Certificate.ProjectedRows

open Orbits Local
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

abbrev Entry := Projected.Row × ProjectedWeights.Assignment

variable (assignments : List ProjectedWeights.Assignment)

def entries : List Entry :=
  ProjectedWeights.rows.zip assignments

def hostMask (i : ℕ) : ℕ :=
  graphMask (ProjectedWeights.catalog[i]?.getD "")

def bucket (i : ℕ) : List Entry :=
  (entries assignments).filter (fun e => e.2.host == i)

def hostPolynomial (i : ℕ) : SparsePolynomial :=
  (bucket assignments i).flatMap ProjectedWeights.polynomial

def coefficientRow (i : ℕ) (coefficients : List Int) : RawHost :=
  ⟨hostMask i, false, coefficients⟩

def check (pair : ℕ × List Int) : Bool :=
  matchesFast (rawHostPolynomial (coefficientRow pair.1 pair.2)) (hostPolynomial assignments pair.1)

private theorem eval_flatMap (value : MomentFunction) (mask : ℕ) (L : List Entry) :
    evaluateHostPolynomial value mask (L.flatMap ProjectedWeights.polynomial) =
      (L.map fun e => evaluateHostPolynomial value mask (ProjectedWeights.polynomial e)).sum := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, evaluateHostPolynomial,
      List.map_append, List.sum_append] at ih ⊢
    rw [ih]

private theorem entries_graph
    (assignments_checked : ProjectedWeights.check ProjectedWeights.catalog assignments = true)
    (e : Entry) (he : e ∈ entries assignments) :
    ProjectedWeights.catalog[e.2.host]? = some e.1.graph := by
  have hc := (Bool.and_eq_true_iff.mp assignments_checked).2
  have hh := List.all_eq_true.mp hc e he
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hh).1

theorem hostPolynomial_value
    (assignments_checked : ProjectedWeights.check ProjectedWeights.catalog assignments = true)
    (value : MomentFunction) (i : ℕ) :
    evaluateHostPolynomial value (hostMask i) (hostPolynomial assignments i) =
      ((bucket assignments i).map (ProjectedWeights.rowValue value)).sum := by
  rw [hostPolynomial, eval_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  have h := List.mem_filter.mp he
  have hi : e.2.host = i := beq_iff_eq.mp h.2
  have hg := entries_graph assignments assignments_checked e h.1
  rw [hi] at hg
  simp only [ProjectedWeights.rowValue, hostMask, hg, Option.getD_some]

private theorem sum_map_add_real {α : Type} (L : List α) (f g : α → ℝ) :
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem sum_map_ite_key (L : List ℕ) (nodup : L.Nodup) (key : ℕ)
    (mem : key ∈ L) (term : ℝ) :
    (L.map fun x => if key = x then term else 0).sum = term := by
  induction L with
  | nil => simp at mem
  | cons hd tl ih =>
    have h := List.nodup_cons.mp nodup
    by_cases eq : key = hd
    · cases eq
      have hz : tl.map (fun x => if key = x then term else 0) = tl.map (fun _ => 0) := by
        apply List.map_congr_left
        intro x hx
        exact if_neg (fun (hx' : key = x) => h.1 (hx'.symm ▸ hx))
      simp [hz]
    · have htl : key ∈ tl := (List.mem_cons.mp mem).resolve_left eq
      simp [eq, ih h.2 htl]

private theorem sum_buckets {α : Type} (L : List α) (masks : List ℕ) (nodup : masks.Nodup)
    (key : α → ℕ) (value : α → ℝ) (covers : ∀ a ∈ L, key a ∈ masks) :
    (masks.map fun m => ((L.filter (fun a => key a == m)).map value).sum).sum =
      (L.map value).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    have hmem : key hd ∈ masks := covers hd List.mem_cons_self
    have htl := ih (fun a ha => covers a (List.mem_cons_of_mem _ ha))
    have value_head (m : ℕ) :
        (((hd :: tl).filter (fun a => key a == m)).map value).sum =
          (if key hd = m then value hd else 0) + ((tl.filter (fun a => key a == m)).map value).sum := by
      by_cases eq : key hd = m <;> simp [eq]
    simp only [value_head, sum_map_add_real, sum_map_ite_key masks nodup _ hmem,
      htl, List.map_cons, List.sum_cons]

private theorem entries_covered
    (assignments_checked : ProjectedWeights.check ProjectedWeights.catalog assignments = true)
    (e : Entry) (he : e ∈ entries assignments) :
    e.2.host ∈ List.range ProjectedWeights.catalog.size := by
  apply List.mem_range.mpr
  by_contra! h
  have hg := entries_graph assignments assignments_checked e he
  simp [Array.getElem?_eq_none (by omega : ProjectedWeights.catalog.size ≤ e.2.host)] at hg

theorem all_hostPolynomial_values
    (assignments_checked : ProjectedWeights.check ProjectedWeights.catalog assignments = true)
    (value : MomentFunction) :
    ((List.range ProjectedWeights.catalog.size).map (fun i =>
      evaluateHostPolynomial value (hostMask i) (hostPolynomial assignments i))).sum =
        ProjectedWeights.weightedSum value assignments := by
  simp only [hostPolynomial_value assignments assignments_checked, bucket, ProjectedWeights.weightedSum]
  exact sum_buckets (entries assignments) _ List.nodup_range (fun e => e.2.host) _
    (entries_covered assignments assignments_checked)

end Jacobson.Certificate.ProjectedRows

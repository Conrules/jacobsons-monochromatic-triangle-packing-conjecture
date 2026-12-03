import Jacobson.CertificateStationarityDegreeCore
import Jacobson.CertificateStationaritySigns
import Jacobson.CertificateRootedNumericsSemantics
import Jacobson.CertificateLabelledScore

/-! Evaluate each integer degree test as a nonnegative root test times its
one-attachment or two-attachment slack. -/
namespace Jacobson.Certificate.Stationarity.Degree

open RootNumerics StationaryDegree Sampling

noncomputable def markedWeight (test : MarkedTest) (weight : Nat → ℝ) : ℝ :=
  (test.1 : ℝ) + ((rootFiveEdges.zip test.2).map fun (e, z, gap) =>
    (z : ℝ) * weight e + (gap : ℝ) * (1 - weight e)).sum

private theorem marked_terms_value (weight : Nat → ℝ) (marked : List (Nat × (Nat × Nat))) :
    ((marked.map (fun p => (p.2.2 : Int))).sum : ℝ) +
      polynomialValue weight (marked.map fun (e, z, gap) => ([e], (z : Int) - gap)) =
    (marked.map fun (e, z, gap) =>
      (z : ℝ) * weight e + (gap : ℝ) * (1 - weight e)).sum := by
  induction marked with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨e, z, gap⟩ := head
    simp only [List.map_cons, List.sum_cons, Int.cast_add, polynomialValue_cons, Int.cast_sub,
      Int.cast_natCast, monomialValue, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    linarith only [ih, show (gap : ℝ) + ((z : ℝ) - gap) * weight e =
      (z : ℝ) * weight e + (gap : ℝ) * (1 - weight e) by ring]

theorem testPolynomial_value (test : MarkedTest) (weight : Nat → ℝ) :
    polynomialValue weight (testPolynomial test) = markedWeight test weight := by
  unfold testPolynomial markedWeight
  simp only [polynomialValue_cons, Int.cast_add, Int.cast_natCast, monomialValue,
    List.map_nil, List.prod_nil, mul_one]
  rw [add_assoc]
  exact congrArg (fun x : ℝ => (test.1 : ℝ) + x)
    (marked_terms_value weight (rootFiveEdges.zip test.2))

theorem markedWeight_nonneg (test : MarkedTest) (weight : Nat → ℝ)
    (bounds : ∀ e ∈ rootFiveEdges, 0 ≤ weight e ∧ weight e ≤ 1) :
    0 ≤ markedWeight test weight := by
  unfold markedWeight
  apply add_nonneg (Nat.cast_nonneg _)
  apply List.sum_nonneg
  intro term member
  obtain ⟨⟨e, z, gap⟩, fromZip, rfl⟩ := List.mem_map.mp member
  have bound := bounds e (List.of_mem_zip fromZip).1
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) bound.1)
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr bound.2))

theorem markedWeight_congr (test : MarkedTest) (w w' : Nat → ℝ)
    (agree : ∀ e ∈ rootFiveEdges, w e = w' e) :
    markedWeight test w = markedWeight test w' := by
  unfold markedWeight
  apply congrArg (fun a : ℝ => (test.1 : ℝ) + a)
  apply congrArg List.sum
  apply List.map_congr_left
  intro term member
  obtain ⟨e, z, gap⟩ := term
  change (z : ℝ) * w e + (gap : ℝ) * (1 - w e) =
    (z : ℝ) * w' e + (gap : ℝ) * (1 - w' e)
  rw [agree e (List.of_mem_zip member).1]

private def linearBlock (constant linear : Int) (p : Polynomial) : Polynomial :=
  p.flatMap fun (m, c) => [(m, constant*c), (sortEdges (4::m), linear*c)]

private theorem linearBlock_value (constant linear : Int) (p : Polynomial) (weight : Nat → ℝ) :
    polynomialValue weight (linearBlock constant linear p) =
      ((constant : ℝ) + (linear : ℝ) * weight 4) * polynomialValue weight p := by
  induction p with
  | nil => simp [linearBlock]
  | cons head tail ih =>
    obtain ⟨m, c⟩ := head
    change polynomialValue weight ((m, constant*c) :: (sortEdges (4::m), linear*c) ::
        linearBlock constant linear tail) = _
    simp only [polynomialValue_cons, ih, Flags.sortEdges_eq, monomialValue_sort, Int.cast_mul]
    simp only [monomialValue, List.map_cons, List.prod_cons]
    ring

private def quadraticBlock (test : Nat) (constant linear bilinear : Int) : Polynomial :=
  let scale : Int := 2 * test
  [([], scale*constant), ([3], scale*linear), ([4], scale*linear), ([3,4], scale*bilinear)]

private theorem quadraticBlock_value (test : Nat) (constant linear bilinear : Int)
    (weight : Nat → ℝ) :
    polynomialValue weight (quadraticBlock test constant linear bilinear) =
      2 * (test : ℝ) * ((constant : ℝ) + (linear : ℝ) * (weight 3 + weight 4) +
        (bilinear : ℝ) * weight 3 * weight 4) := by
  simp [quadraticBlock, monomialValue]
  ring

noncomputable def spreadSlack (x y : ℝ) : ℝ :=
  certificateLower * certificateUpper - (certificateLower+certificateUpper)/2 * (x+y) + x*y

noncomputable def signedSlack (same : Bool) (x y : ℝ) : ℝ :=
  1/25 - certificateEta - (1/5) * (x+y) +
    (1 - (if same then (1 : ℝ) else -1) * spread^2) * x*y

private theorem labelled_blocks (data : Tables) (mask : Nat) :
    labelled data mask =
      linearBlock 495787 (-2500000) (testPolynomial (linearTests data mask).1) ++
      linearBlock (-201721) 1000000 (testPolynomial (linearTests data mask).2) ++
      quadraticBlock (quadraticTests data mask).1 (495787*201721) (-500044750000) 2500000000000 ++
      quadraticBlock (quadraticTests data mask).2 39999954671 (-200000000000)
        (if mask.testBit 3 == mask.testBit 4 then 999928089600 else 1000071910400) := rfl

theorem labelled_value (data : Tables) (mask : Nat) (weight : Nat → ℝ) :
    polynomialValue weight (labelled data mask) =
      2500000 * markedWeight (linearTests data mask).1 weight * (certificateLower - weight 4) +
      1000000 * markedWeight (linearTests data mask).2 weight * (weight 4 - certificateUpper) +
      5000000000000 * ((quadraticTests data mask).1 : ℝ) * spreadSlack (weight 3) (weight 4) +
      2000000000000 * ((quadraticTests data mask).2 : ℝ) *
        signedSlack (mask.testBit 3 == mask.testBit 4) (weight 3) (weight 4) := by
  simp only [labelled_blocks, polynomialValue_append, linearBlock_value, quadraticBlock_value,
    testPolynomial_value]
  by_cases same : mask.testBit 3 = mask.testBit 4
  · simp only [same, beq_self_eq_true, if_true]
    norm_num [spreadSlack, signedSlack, certificateLower, certificateUpper, certificateEta, spread, a₀]
    ring
  · have h : (mask.testBit 3 == mask.testBit 4) = false := beq_eq_false_iff_ne.mpr same
    simp only [h, Bool.false_eq_true, if_false]
    norm_num [spreadSlack, signedSlack, certificateLower, certificateUpper, certificateEta, spread, a₀]
    ring

private theorem rootFive_lt (e : Nat) (member : e ∈ rootFiveEdges) : e < 15 := by
  have all : rootFiveEdges.all (fun i => decide (i < 15)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all e member)

private theorem testPolynomial_legal (test : MarkedTest) (term : Monomial × Int)
    (member : term ∈ testPolynomial test) (e : Nat) (edge : e ∈ term.1) : e < 15 := by
  simp only [testPolynomial] at member
  rcases List.mem_cons.mp member with rfl | next
  · simp at edge
  · obtain ⟨⟨i, z, gap⟩, present, rfl⟩ := List.mem_map.mp next
    have hi := rootFive_lt i (List.of_mem_zip present).1
    simpa only [List.mem_singleton.mp edge] using hi

private theorem linearBlock_legal (test : MarkedTest) (constant linear : Int)
    (term : Monomial × Int) (member : term ∈ linearBlock constant linear (testPolynomial test))
    (e : Nat) (edge : e ∈ term.1) : e < 15 := by
  obtain ⟨⟨monomial, coefficient⟩, fromTest, relation⟩ := List.mem_flatMap.mp member
  rcases List.mem_cons.mp relation with rfl | next
  · exact testPolynomial_legal _ _ fromTest _ edge
  · obtain rfl := List.mem_singleton.mp next
    rw [Flags.sortEdges_eq] at edge
    rcases List.mem_cons.mp ((sortMonomial_perm _).mem_iff.mp edge) with rfl | tail
    · decide
    · exact testPolynomial_legal _ _ fromTest _ tail

private theorem quadraticBlock_legal (test : Nat) (constant linear bilinear : Int)
    (term : Monomial × Int) (member : term ∈ quadraticBlock test constant linear bilinear)
    (e : Nat) (edge : e ∈ term.1) : e < 15 := by
  simp only [quadraticBlock, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at edge <;> omega

private theorem append_legal {p q : Polynomial}
    (hp : ∀ term ∈ p, ∀ e ∈ term.1, e < 15)
    (hq : ∀ term ∈ q, ∀ e ∈ term.1, e < 15) :
    ∀ term ∈ p ++ q, ∀ e ∈ term.1, e < 15 := by
  intro term member e edge
  rcases List.mem_append.mp member with fromLeft | fromRight
  · exact hp term fromLeft e edge
  · exact hq term fromRight e edge

theorem labelled_legal (data : Tables) : LegalLabelledPolynomial (labelled data) := by
  intro mask
  rw [labelled_blocks]
  exact append_legal
    (append_legal
      (append_legal
        (linearBlock_legal (linearTests data mask).1 495787 (-2500000))
        (linearBlock_legal (linearTests data mask).2 (-201721) 1000000))
      (quadraticBlock_legal (quadraticTests data mask).1 (495787*201721) (-500044750000) 2500000000000))
    (quadraticBlock_legal (quadraticTests data mask).2 39999954671 (-200000000000)
      (if mask.testBit 3 == mask.testBit 4 then 999928089600 else 1000071910400))

#print axioms labelled_value
#print axioms labelled_legal

end Jacobson.Certificate.Stationarity.Degree

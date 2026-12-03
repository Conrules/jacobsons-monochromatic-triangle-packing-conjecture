import Jacobson.CertificateLocal

namespace Jacobson.Certificate.Assembly

open Orbits Local

private theorem evaluate_add_same_basis (value : MomentFunction) (mask : Nat)
    (basis : List Monomial) (left right : List Int) (sameLength : left.length = right.length) :
    evaluateHostPolynomial value mask (basis.zip (List.zipWith (· + ·) left right)) =
      evaluateHostPolynomial value mask (basis.zip left) +
        evaluateHostPolynomial value mask (basis.zip right) := by
  induction basis generalizing left right with
  | nil => simp [evaluateHostPolynomial]
  | cons monomial tail ih =>
    cases left with
    | nil =>
      have h : right = [] := List.length_eq_zero_iff.mp sameLength.symm
      subst right
      simp [evaluateHostPolynomial]
    | cons lhs lt =>
      cases right with
      | nil => simp at sameLength
      | cons rhs rt =>
        have h : lt.length = rt.length := by simpa using sameLength
        have ht := ih lt rt h
        simp only [evaluateHostPolynomial, List.zipWith_cons_cons, List.zip_cons_cons,
          List.map_cons, List.sum_cons, Int.cast_add, add_mul] at ht ⊢
        rw [ht]
        ring

private def addHosts (left right : RawHost) : RawHost :=
  ⟨left.mask, left.degreeThree, List.zipWith (· + ·) left.coefficients right.coefficients⟩

private theorem addHosts_value (left right : RawHost) (value : MomentFunction)
    (sameMask : left.mask = right.mask) (sameDegree : left.degreeThree = right.degreeThree)
    (sameLength : left.coefficients.length = right.coefficients.length) :
    (addHosts left right).rawValue value = left.rawValue value + right.rawValue value := by
  simp only [rawValue_eq_polynomial, rawHostPolynomial, addHosts]
  have sameBasis : left.basis = right.basis := by simp only [RawHost.basis, sameDegree]
  change evaluateHostPolynomial value left.mask
    (left.basis.zip (List.zipWith (· + ·) left.coefficients right.coefficients)) = _
  rw [← sameMask, ← sameBasis]
  exact evaluate_add_same_basis value left.mask left.basis _ _ sameLength

structure Components where
  total : RawHost
  localRows : RawHost
  feeRows : RawHost
  gramRows : RawHost

private def sameShape (left right : RawHost) : Bool :=
  (left.mask == right.mask) && (left.degreeThree == right.degreeThree) &&
    (left.coefficients.length == right.coefficients.length)

def Components.check (block : Components) : Bool :=
  sameShape block.total block.localRows &&
    sameShape block.total block.feeRows &&
    sameShape block.total block.gramRows &&
    (block.total.coefficients ==
      (addHosts (addHosts block.localRows block.feeRows) block.gramRows).coefficients)

private theorem same_shape (left right : RawHost) (checked : sameShape left right = true) :
    left.mask = right.mask ∧ left.degreeThree = right.degreeThree ∧
      left.coefficients.length = right.coefficients.length := by
  have h := Bool.and_eq_true_iff.mp checked
  have h' := Bool.and_eq_true_iff.mp h.1
  exact ⟨beq_iff_eq.mp h'.1, beq_iff_eq.mp h'.2, beq_iff_eq.mp h.2⟩

private theorem host_eq {left right : RawHost}
    (mask : left.mask = right.mask) (degree : left.degreeThree = right.degreeThree)
    (coefficients : left.coefficients = right.coefficients) : left = right := by
  cases left
  cases right
  simp_all

/-- Numerical host coefficient addition supplies the exact decomposition
of the hosted moment polynomial. The row inequalities are separate. -/
theorem Components.evaluate (block : Components) (checked : block.check = true)
    (value : MomentFunction) :
    block.total.rawValue value = block.localRows.rawValue value + block.feeRows.rawValue value +
      block.gramRows.rawValue value := by
  have h := Bool.and_eq_true_iff.mp checked
  have h' := Bool.and_eq_true_iff.mp h.1
  have h'' := Bool.and_eq_true_iff.mp h'.1
  obtain ⟨localMask, localDegree, localLength⟩ := same_shape _ _ h''.1
  obtain ⟨feeMask, feeDegree, feeLength⟩ := same_shape _ _ h''.2
  obtain ⟨gramMask, gramDegree, gramLength⟩ := same_shape _ _ h'.2
  have localFeeLen := localLength.symm.trans feeLength
  have jointLen :
      (addHosts block.localRows block.feeRows).coefficients.length =
        block.gramRows.coefficients.length := by
    change (List.zipWith (· + ·) block.localRows.coefficients block.feeRows.coefficients).length =
      block.gramRows.coefficients.length
    rw [List.length_zipWith, min_eq_left localFeeLen.le, ← localLength, gramLength]
  have totalEq :
      block.total = addHosts (addHosts block.localRows block.feeRows) block.gramRows := by
    exact host_eq localMask localDegree (beq_iff_eq.mp h.2)
  rw [totalEq, addHosts_value (addHosts block.localRows block.feeRows) block.gramRows value
    (localMask.symm.trans gramMask)
    (localDegree.symm.trans gramDegree) jointLen,
    addHosts_value _ _ value (localMask.symm.trans feeMask)
      (localDegree.symm.trans feeDegree) localFeeLen]

theorem evaluate_components (blocks : List Components) (checked : blocks.all Components.check = true)
    (value : MomentFunction) :
    (blocks.map fun b => b.total.rawValue value).sum =
      (blocks.map fun b => b.localRows.rawValue value).sum +
        (blocks.map fun b => b.feeRows.rawValue value).sum +
        (blocks.map fun b => b.gramRows.rawValue value).sum := by
  induction blocks with
  | nil => simp
  | cons hd tail ih =>
    have proper := Bool.and_eq_true_iff.mp checked
    simp only [List.map_cons, List.sum_cons, hd.evaluate proper.1 value, ih proper.2]
    ring

private def zeroHost (host : RawHost) : RawHost :=
  ⟨host.mask,host.degreeThree,List.replicate host.coefficients.length 0⟩

private theorem zeroHost_value (host : RawHost) (value : MomentFunction) :
    (zeroHost host).rawValue value = 0 := by
  unfold RawHost.rawValue RawHost.terms
  rw [List.map_map]
  apply List.sum_eq_zero
  intro s hs
  obtain ⟨⟨m,c⟩, hmem, rfl⟩ := List.mem_map.mp hs
  have hc := (List.of_mem_zip hmem).2
  change c ∈ List.replicate host.coefficients.length 0 at hc
  simp [Term.value,(List.mem_replicate.mp hc).2]

private def sumHosts (shape : RawHost) : List RawHost → RawHost
  | [] => zeroHost shape
  | head::tail => addHosts head (sumHosts shape tail)

private theorem sumHosts_shape (total : RawHost) (parts : List RawHost)
    (h : ∀ row ∈ parts, sameShape total row = true) :
    (sumHosts total parts).mask = total.mask ∧
    (sumHosts total parts).degreeThree = total.degreeThree ∧
    (sumHosts total parts).coefficients.length = total.coefficients.length := by
  induction parts with
  | nil => simp [sumHosts,zeroHost]
  | cons head tail ih =>
    obtain ⟨hm,hd,hl⟩ := same_shape _ _ (h head List.mem_cons_self)
    obtain ⟨_,_,ht⟩ := ih (fun row hr => h row (List.mem_cons_of_mem _ hr))
    refine ⟨hm.symm,hd.symm,?_⟩
    simp only [sumHosts,addHosts,List.length_zipWith,ht,← hl,min_self]

private theorem sumHosts_value (total : RawHost) (parts : List RawHost)
    (h : ∀ row ∈ parts, sameShape total row = true) (value : MomentFunction) :
    (sumHosts total parts).rawValue value = (parts.map fun row => row.rawValue value).sum := by
  induction parts with
  | nil => exact zeroHost_value _ _
  | cons head tail ih =>
    obtain ⟨hm,hd,hl⟩ := same_shape _ _ (h head List.mem_cons_self)
    have htail (row : RawHost) (hr : row ∈ tail) := h row (List.mem_cons_of_mem _ hr)
    obtain ⟨tm,td,tl⟩ := sumHosts_shape total tail htail
    rw [sumHosts, addHosts_value _ _ value (hm.symm.trans tm.symm)
      (hd.symm.trans td.symm) (hl.symm.trans tl.symm),ih htail]
    rfl

/-- The integer coefficient lists of finitely many summands have the same
host, degree and length, and add to the specified total. -/
def checkHostSum (total : RawHost) (parts : List RawHost) : Bool :=
  parts.all (sameShape total) &&
    (total.coefficients == (sumHosts total parts).coefficients)

theorem checkHostSum_sound (total : RawHost) (parts : List RawHost)
    (checked : checkHostSum total parts = true) (value : MomentFunction) :
    total.rawValue value = (parts.map fun row => row.rawValue value).sum := by
  obtain ⟨hshape,hcoeff⟩ := Bool.and_eq_true_iff.mp checked
  have hh := List.all_eq_true.mp hshape
  obtain ⟨hm,hd,_⟩ := sumHosts_shape total parts hh
  have he := host_eq hm.symm hd.symm (beq_iff_eq.mp hcoeff)
  exact congrArg (fun row => RawHost.rawValue row value) he |>.trans
    (sumHosts_value total parts hh value)


end Jacobson.Certificate.Assembly

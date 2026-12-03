import Jacobson.CertificatePackedGramFast

/-! Verify one column of a Gram matrix using integer arithmetic. The
signed vector is stored as the difference of two nonnegative packed vectors.
Each matrix column then requires one wide inner product, without unpacking
the left vector separately at every scalar multiplication. -/
namespace Jacobson.Certificate.PackedGram

def natDigits (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | size+1, n => (n % base) :: natDigits base size (n / base)

@[simp] theorem natDigits_length (base size value : Nat) :
    (natDigits base size value).length = size := by
  induction size generalizing value with
  | zero => rfl
  | succ size ih => simp [natDigits, ih]

theorem natDigits_get (base size value index : Nat) (h : index < size) :
    (natDigits base size value)[index]?.getD 0 = (value / base ^ index) % base := by
  induction size generalizing value index with
  | zero => omega
  | succ size ih =>
    cases index with
    | zero => simp [natDigits]
    | succ index =>
      simp only [natDigits, List.getElem?_cons_succ, ih _ _ (by omega : index < size),
        Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm base]

theorem encode_natDigits (base size value : Nat) :
    encode (base : Int) ((natDigits base size value).map Int.ofNat) =
      (value % base ^ size : Nat) := by
  induction size generalizing value with
  | zero => simp [natDigits, encode]
  | succ size ih =>
    rw [natDigits, List.map_cons, encode, ih, pow_succ', Nat.mod_mul]
    push_cast
    rfl

private theorem encode_zipWith_sub (base : Int) (xs ys : List Int)
    (len : xs.length = ys.length) :
    encode base (List.zipWith (· - ·) xs ys) = encode base xs - encode base ys := by
  induction xs generalizing ys with
  | nil =>
    have hy : ys = [] := List.length_eq_zero_iff.mp len.symm
    subst ys
    simp [encode]
  | cons x tl ih =>
    cases ys with
    | nil => simp at len
    | cons y rest =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [List.zipWith_cons_cons, encode, ih rest len]
      ring

structure WideRankVector where
  multiplier : Nat
  positive : Nat
  negative : Nat

def WideRankVector.decode (base size : Nat) (r : WideRankVector) : RankVector :=
  ⟨r.multiplier,
    List.zipWith (· - ·) ((natDigits base size r.positive).map Int.ofNat)
      ((natDigits base size r.negative).map Int.ofNat)⟩

@[simp] theorem WideRankVector.length_decode (base size : Nat) (r : WideRankVector) :
    (r.decode base size).vector.length = size := by
  simp [WideRankVector.decode, List.length_zipWith]

def WideRankVector.leftPacked (base size : Nat) (r : WideRankVector) : Int :=
  ((r.positive % base ^ size : Nat) : Int) - (r.negative % base ^ size : Nat)

theorem WideRankVector.encode_eq (base size : Nat) (r : WideRankVector) :
    encode (base : Int) (r.decode base size).vector = r.leftPacked base size := by
  unfold WideRankVector.decode WideRankVector.leftPacked
  rw [encode_zipWith_sub _ _ _ (by simp), encode_natDigits, encode_natDigits]

def WideRankVector.coefficient (base : Nat) (r : WideRankVector) (j : Nat) : Int :=
  (((r.positive / base ^ j) % base : Nat) : Int) - ((r.negative / base ^ j) % base : Nat)

theorem WideRankVector.coefficient_eq (base size : Nat) (r : WideRankVector) (j : Nat)
    (hj : j < size) : ((r.decode base size).vector[j]?.getD 0) = r.coefficient base j := by
  unfold WideRankVector.decode WideRankVector.coefficient
  simp only [List.getElem?_zipWith, List.getElem?_map]
  have hp : j < (natDigits base size r.positive).length := by simpa using hj
  have hn : j < (natDigits base size r.negative).length := by simpa using hj
  have h₁ := natDigits_get base size r.positive j hj
  have h₂ := natDigits_get base size r.negative j hj
  simp only [List.getElem?_eq_getElem hp, Option.getD_some] at h₁
  simp only [List.getElem?_eq_getElem hn, Option.getD_some] at h₂
  simp only [List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hn, Option.map_some,
    Option.getD_some, h₁, h₂]
  rfl

def WideRankVector.columnPacked (base size : Nat) (r : WideRankVector) (j : Nat) : Int :=
  (r.multiplier : Int) * (r.leftPacked base size * r.coefficient base j)

private theorem slice_singleton (r : RankVector) (j : Nat) (hj : j < r.vector.length) :
    (r.slice j 1).right = [r.vector[j]] := by
  change (r.vector.drop j).take 1 = _
  rw [List.take_one, List.head?_drop, List.getElem?_eq_getElem hj]
  rfl

theorem WideRankVector.columnPacked_eq (base size : Nat) (r : WideRankVector) (j : Nat)
    (hj : j < size) :
    ((r.decode base size).slice j 1).packed (base : Int) = r.columnPacked base size j := by
  have hd : j < (r.decode base size).vector.length := by simpa using hj
  unfold RankTerm.packed WideRankVector.columnPacked
  rw [slice_singleton _ _ hd, encode, encode, mul_zero, add_zero]
  have hleft : ((r.decode base size).slice j 1).left = (r.decode base size).vector := rfl
  rw [hleft, r.encode_eq]
  have hc := r.coefficient_eq base size j hj
  change (r.multiplier : Int) * _ = _
  simpa only [List.getElem?_eq_getElem hd, Option.getD_some] using
    congrArg (fun c : Int => (r.multiplier : Int) * (r.leftPacked base size * c)) hc

def WideRankVector.checkBounds (base size magnitude : Nat) (row : WideRankVector) : Bool :=
  (row.decode base size).vector.all fun x => decide (|x| ≤ (magnitude : Int))

def WideRankVector.columnSum (base size : Nat) (rows : List WideRankVector) (j : Nat) : Int :=
  (rows.map fun row => row.columnPacked base size j).sum

theorem WideRankVector.columnSum_append (base size index : Nat)
    (a b : List WideRankVector) : columnSum base size (a ++ b) index =
      columnSum base size a index + columnSum base size b index := by
  simp [columnSum]

def WideRankVector.rowsBound (magnitude : Nat) (rows : List WideRankVector) : Int :=
  (rows.map fun row => (row.multiplier : Int) * magnitude * magnitude).sum

private theorem row_bound (base size magnitude j : Nat) (r : WideRankVector) (hj : j < size)
    (bound : r.checkBounds base size magnitude = true) :
    ((r.decode base size).slice j 1).bound ≤ (r.multiplier : Int) * magnitude * magnitude := by
  have hbound (x : Int) (hx : x ∈ (r.decode base size).vector) : |x| ≤ (magnitude : Int) :=
    of_decide_eq_true (List.all_eq_true.mp bound x hx)
  have hmax : maxAbs (r.decode base size).vector ≤ (magnitude : Int) := by
    generalize (r.decode base size).vector = l at hbound
    induction l with
    | nil => exact Int.natCast_nonneg _
    | cons x xs ih =>
      exact max_le (hbound x List.mem_cons_self)
        (ih fun y hy => hbound y (List.mem_cons_of_mem _ hy))
  have hj' : j < (r.decode base size).vector.length := by simpa using hj
  have hright : maxAbs ((r.decode base size).slice j 1).right ≤ (magnitude : Int) := by
    simp only [slice_singleton _ _ hj', maxAbs, max_le_iff]
    exact ⟨hbound _ (List.getElem_mem hj'), Int.natCast_nonneg _⟩
  change |(r.multiplier : Int)| * maxAbs ((r.decode base size).slice j 1).right *
    maxAbs (r.decode base size).vector ≤ _
  rw [abs_of_nonneg (Int.natCast_nonneg r.multiplier)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hright (Int.natCast_nonneg r.multiplier))
    hmax (maxAbs_nonneg _) (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))

theorem WideRankVector.column_sound (base size magnitude j : Nat) (rows : List WideRankVector)
    (claimed : List Int) (hj : j < size) (hb : 0 < base)
    (accepted : rows.all (WideRankVector.checkBounds base size magnitude) = true)
    (sameLength : claimed.length = size)
    (enough : rowsBound magnitude rows + maxAbs claimed < (base : Int))
    (same : columnSum base size rows j = encode (base : Int) claimed) :
    sumCoefficients size (rows.map fun row => (row.decode base size).slice j 1) = claimed := by
  let terms := rows.map fun row => (row.decode base size).slice j 1
  have hlen (r : RankTerm) (hr : r ∈ terms) : r.coefficients.length = size := by
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp hr
    have hshape : ((row.decode base size).slice j 1).shape size 1 = true := by
      have hj' : j < (row.decode base size).vector.length := by simpa using hj
      have hleft : ((row.decode base size).slice j 1).left.length = size :=
        row.length_decode base size
      simp only [RankTerm.shape, hleft, slice_singleton _ _ hj', List.length_singleton,
        beq_self_eq_true, Bool.and_self]
    simpa only [Nat.mul_one] using RankTerm.coefficients_length _ _ _ hshape
  have hs : ∀ rs : List WideRankVector,
      rs.all (WideRankVector.checkBounds base size magnitude) = true →
      ((rs.map fun r => ((r.decode base size).slice j 1).bound).sum ≤ rowsBound magnitude rs) := by
    intro rs ha
    induction rs with
    | nil => exact le_rfl
    | cons r rs ih =>
      obtain ⟨hr, ht⟩ := Bool.and_eq_true_iff.mp ha
      exact add_le_add (row_bound base size magnitude j r hj hr) (ih ht)
  apply eq_of_encode_eq (base : Int) (rowsBound magnitude rows) (maxAbs claimed)
    (by exact_mod_cast hb) enough _ _
  · rw [sumCoefficients_length _ _ hlen, sameLength]
  · intro x hx
    exact (abs_le_sum_bounds _ _ _ hx).trans (by simpa only [terms, List.map_map,
      Function.comp_def] using (hs rows accepted))
  · exact fun _ hx => abs_le_maxAbs hx
  · rw [encode_sumCoefficients _ _ _ hlen, ← same]
    unfold columnSum
    change (List.map _ (rows.map _)).sum = _
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun row _ => row.columnPacked_eq base size j hj

theorem WideRankVector.column_sound_encoded (base size magnitude cap j : Nat)
    (rows : List WideRankVector) (claimed : WideRankVector) (hj : j < size) (hb : 0 < base)
    (accepted : rows.all (WideRankVector.checkBounds base size magnitude) = true)
    (acceptedColumn : claimed.checkBounds base size cap = true)
    (enough : rowsBound magnitude rows + (cap : Int) < (base : Int))
    (same : columnSum base size rows j = claimed.leftPacked base size) :
    sumCoefficients size (rows.map fun row => (row.decode base size).slice j 1) =
      (claimed.decode base size).vector := by
  have h (x : Int) (hx : x ∈ (claimed.decode base size).vector) : |x| ≤ (cap : Int) :=
    of_decide_eq_true (List.all_eq_true.mp acceptedColumn x hx)
  have hc : maxAbs (claimed.decode base size).vector ≤ (cap : Int) := by
    generalize (claimed.decode base size).vector = l at h
    induction l with
    | nil => exact Int.natCast_nonneg _
    | cons x xs ih =>
      exact max_le (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
  exact column_sound base size magnitude j rows _ hj hb accepted (claimed.length_decode _ _)
    ((add_le_add le_rfl hc).trans_lt enough) (same.trans (claimed.encode_eq _ _).symm)

theorem rankSlices_eq_columns (rows : List RankVector) (dimension offset : Nat)
    (shape : ∀ row ∈ rows, row.vector.length = dimension) (columns : List (List Int))
    (bounded : offset + columns.length ≤ dimension)
    (exactColumn : ∀ j (hj : j < columns.length),
      sumCoefficients dimension (rows.map (RankVector.slice (offset+j) 1)) = columns[j]) :
    sumCoefficients (dimension * columns.length)
      (rows.map (RankVector.slice offset columns.length)) = columns.flatten := by
  induction columns generalizing offset with
  | nil =>
    change sumCoefficients (dimension * 0) (rows.map (RankVector.slice offset 0)) = []
    apply List.length_eq_zero_iff.mp
    apply (sumCoefficients_length _ _ ?_).trans (Nat.mul_zero _)
    intro term present
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp present
    simp [RankTerm.coefficients, RankVector.slice, outer]
  | cons head tail ih =>
    have split : (head :: tail).length = 1 + tail.length := by simp [Nat.add_comm]
    have splitBound : offset + 1 + tail.length ≤ dimension := by
      simp only [List.length_cons] at bounded
      omega
    rw [split, rankSlices_append rows dimension offset 1 tail.length shape splitBound]
    have headEq := exactColumn 0 (by simp)
    change sumCoefficients dimension (rows.map (RankVector.slice (offset+0) 1)) = head at headEq
    rw [Nat.add_zero] at headEq
    rw [Nat.mul_one, headEq]
    have tailEq := ih (offset+1) (by have := bounded; simp only [List.length_cons] at this; omega)
      (fun j hj => by
        have goal := exactColumn (j+1) (by simp [hj])
        change sumCoefficients dimension (rows.map (RankVector.slice (offset+(j+1)) 1)) = tail[j] at goal
        rwa [show offset+(j+1) = offset+1+j by omega] at goal)
    rw [tailEq, List.flatten_cons]

end Jacobson.Certificate.PackedGram

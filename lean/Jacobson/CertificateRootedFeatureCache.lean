import Jacobson.CertificateRootedStateTable

/-! Reuse the small lists of marked flag indices for each attachment
word. Reading a certified list replaces repeatedly assembling it from
the full scheme array. -/

namespace Jacobson.Certificate.RootNumerics

abbrev Features := List (Nat × List Nat)

structure FeatureTable where
  left : Array Features
  right : Array Features

def FeatureTable.at (table : FeatureTable) (right : Bool) (code : Nat) : Features :=
  ((if right then table.right else table.left)[code]?).getD []

def FeatureTable.check (table : FeatureTable) (scheme : Scheme) (dim : Nat) : Bool :=
  (List.range (2^scheme.left.length)).all (fun code =>
    table.at false code == scheme.featuresAt dim code false) &&
  (List.range (2^scheme.right.length)).all (fun code =>
    table.at true code == scheme.featuresAt dim code true)

theorem FeatureTable.at_eq (table : FeatureTable) (scheme : Scheme) (dim : Nat) (right : Bool)
    (code : Nat) (checked : table.check scheme dim = true)
    (valid : code < 2^(if right then scheme.right else scheme.left).length) :
    table.at right code = scheme.featuresAt dim code right := by
  obtain ⟨left,rightSide⟩ := Bool.and_eq_true_iff.mp checked
  cases right
  · exact beq_iff_eq.mp (List.all_eq_true.mp left code (List.mem_range.mpr valid))
  · exact beq_iff_eq.mp (List.all_eq_true.mp rightSide code (List.mem_range.mpr valid))

def Family.orientAtFeatures (family : Family) (table : FeatureTable) (entry : Nat → Nat → Int)
    (root left right : Nat) : Polynomial :=
  if root == family.rootMask then
    let leftFeatures := table.at false left
    let rightFeatures := table.at true right
    family.factor.flatMap fun (m,a) =>
      rightFeatures.flatMap fun (j,r) =>
        leftFeatures.map fun (i,l) =>
          (sortEdges (m ++ sortEdges (l ++ r)), (-1)*(a*entry i j))
  else []

theorem Family.orientAtFeatures_eq (family : Family) (table : FeatureTable)
    (entry : Nat → Nat → Int) (root left right : Nat)
    (checked : table.check family.scheme family.dim = true)
    (lvalid : left < 2^family.scheme.left.length) (rvalid : right < 2^family.scheme.right.length) :
    family.orientAtFeatures table entry root left right = family.orientAt entry root left right := by
  simp only [orientAtFeatures,orientAt, table.at_eq _ _ false left checked lvalid,
    table.at_eq _ _ true right checked rvalid]

def Group.atCodesFeatures (group : Group) (features : Nat → FeatureTable) (entry : Entry)
    (left right : Nat) : Polynomial :=
  group.families.flatMap fun (f,g) =>
    f.orientAtFeatures (features g) (entry g) group.rootMask left right

theorem Group.atCodesFeatures_eq (group : Group) (features : Nat → FeatureTable)
    (entry : Entry) (left right : Nat)
    (shapes : ∀ pair ∈ group.families, pair.1.layout = group.layout)
    (checked : ∀ pair ∈ group.families,
      (features pair.2).check pair.1.scheme pair.1.dim = true)
    (lvalid : left < 2^group.layout.left.length) (rvalid : right < 2^group.layout.right.length) :
    group.atCodesFeatures features entry left right = group.atCodes entry left right := by
  simp only [atCodesFeatures, atCodes, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  rintro ⟨family,index⟩ hmem
  have h := shapes (family,index) hmem
  have hl : family.scheme.left = group.layout.left := congrArg Layout.left h
  have hr : family.scheme.right = group.layout.right := congrArg Layout.right h
  exact family.orientAtFeatures_eq (features index) (entry index) group.rootMask left right
    (checked (family,index) hmem) (hl ▸ lvalid) (hr ▸ rvalid)

def checkStateWindowFeatures (group : Group) (window : StateWindow)
    (features : Nat → FeatureTable) (entry : Entry) : Bool :=
  (List.range window.rows.size).all fun i =>
    (List.range (2^group.layout.right.length)).all fun j =>
      window.atOffset i j ==
        normalize (group.atCodesFeatures features entry (window.first+i) j)

theorem checkStateWindow_of_features (group : Group) (window : StateWindow)
    (features : Nat → FeatureTable) (entry : Entry)
    (shapes : ∀ pair ∈ group.families, pair.1.layout = group.layout)
    (checked : ∀ pair ∈ group.families,
      (features pair.2).check pair.1.scheme pair.1.dim = true)
    (span : window.first + window.rows.size ≤ 2^group.layout.left.length)
    (windowChecked : checkStateWindowFeatures group window features entry = true) :
    checkStateWindow group window entry = true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  have route := group.atCodesFeatures_eq features entry (window.first+i) j shapes checked
    (by have := List.mem_range.mp hi; omega) (List.mem_range.mp hj)
  have found := List.all_eq_true.mp (List.all_eq_true.mp windowChecked i hi) j hj
  rw [route] at found
  exact found

#print axioms checkStateWindow_of_features

end Jacobson.Certificate.RootNumerics

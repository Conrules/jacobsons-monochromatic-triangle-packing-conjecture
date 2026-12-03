import Jacobson.CertificateActiveStateKernel
import Jacobson.CertificateRootedWindowStreamSound

namespace Jacobson.Certificate.RootNumerics.ActiveState

private theorem remove_zero (p : Polynomial) (w : Nat → ℝ) :
    polynomialValue w (p.filter (fun t => t.2 != 0)) = polynomialValue w p := by
  induction p with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨m,c⟩
    by_cases hc : c = 0 <;> simp [hc, List.filter_cons, ih]

private theorem coefficients_zero (p : Polynomial) (w : Nat → ℝ) (z : ∀ t ∈ p, t.2 = 0) :
    polynomialValue w p = 0 := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨m,c⟩
    have hc : c = 0 := z _ List.mem_cons_self
    have tail := ih (fun a ha => z a (List.mem_cons_of_mem _ ha))
    simp [hc,tail]

private theorem orient_zero (f : Family) (root left right : Nat) (w : Nat → ℝ) :
    polynomialValue w (f.orientAt (fun _ _ => 0) root left right) = 0 := by
  apply coefficients_zero
  intro t ht
  unfold Family.orientAt at ht
  split at ht
  · obtain ⟨⟨m,a⟩,_,hs⟩ := List.mem_flatMap.mp ht
    obtain ⟨⟨j,v⟩,_,hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨⟨i,u⟩,_,rfl⟩ := List.mem_map.mp hs
    simp
  · simp at ht

private theorem restrict_families (fs : List (Family × Nat)) (ids : List Nat) (e : Entry)
    (z : ∀ i ∈ fs.map Prod.snd, ids.contains i = false → e i = fun _ _ => 0)
    (root l r : Nat) (w : Nat → ℝ) :
    polynomialValue w ((fs.filter (fun f => ids.contains f.2)).flatMap
      fun (f,i) => f.orientAt (e i) root l r) =
    polynomialValue w (fs.flatMap fun (f,i) => f.orientAt (e i) root l r) := by
  induction fs with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨f,i⟩
    have tail := ih (fun j hj => z j (List.mem_cons_of_mem _ hj))
    cases keep : ids.contains i with
    | true => simp only [List.filter_cons,keep,List.flatMap_cons,polynomialValue_append,tail,ite_true]
    | false =>
      have zi := z i List.mem_cons_self keep
      simp only [List.filter_cons,keep,Bool.false_eq_true,if_false,List.flatMap_cons,polynomialValue_append,zi,orient_zero,zero_add,tail]

theorem restricted_atCodes (g : Group) (ids : List Nat) (e : Entry)
    (z : ∀ i ∈ g.families.map Prod.snd, ids.contains i = false → e i = fun _ _ => 0)
    (l r : Nat) (w : Nat → ℝ) :
    polynomialValue w ((g.families.filter (fun f => ids.contains f.2)).flatMap
      fun (f,i) => f.orientAt (e i) g.rootMask l r) = polynomialValue w (g.atCodes e l r) :=
  restrict_families _ _ _ z _ _ _ _

theorem values {g : Group} {ids : List Nat} {e : Entry} {window : StateWindow} {bits : Nat}
    (z : ∀ i ∈ g.families.map Prod.snd, ids.contains i = false → e i = fun _ _ => 0)
    (h : check bits ids g window e = true) : window.ValuesCorrect g e := by
  intro l hl r hr w
  have row := List.all_eq_true.mp h l (List.mem_range.mpr hl)
  have cell := List.all_eq_true.mp row r (List.mem_range.mpr hr)
  rw [StateStream.matches_eq] at cell
  rw [PackedPolynomial.sound bits _ _ w cell]
  unfold activeCodes Group.atCodes
  rw [remove_zero, restrict_families _ _ _ z]

#print axioms values
end Jacobson.Certificate.RootNumerics.ActiveState

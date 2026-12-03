import Jacobson.CertificateTransportSemantics
import Mathlib.Data.Nat.Bitwise

/-! An exact bitset checker for six-vertex isomorphism-class coverage.
Each bit is a labeled host. Swapping two graph-coordinate bits moves the
selected host bits by the difference of the two coordinate powers. -/
namespace Jacobson.Certificate.UniversalLower.Catalog.Bitset

open Relabeling

def plane (j : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if j = n then (2 ^ (2 ^ n) - 1) <<< (2 ^ n)
    else let lower := plane j n; lower ||| (lower <<< (2 ^ n))

theorem plane_bit (j n i : Nat) :
    (plane j n).testBit i = (decide (i < 2 ^ n) && i.testBit j) := by
  induction n generalizing i with
  | zero =>
    by_cases h : i < 1
    · have hi : i = 0 := by omega
      simp [plane, hi]
    · simp [plane, h]
  | succ n ih =>
    have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    by_cases h : j = n
    · subst j
      simp only [plane, ↓reduceIte, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      rw [hp]
      by_cases h₀ : i < 2 ^ n
      · simp [Nat.not_le_of_gt h₀, Nat.testBit_lt_two_pow h₀]
      · by_cases h₁ : i < 2 ^ n + 2 ^ n
        · have hi : i - 2 ^ n < 2 ^ n := by omega
          have hb : i.testBit n = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
            (Nat.le_of_not_gt h₀) (hp.symm ▸ h₁)
          simp [h₁, hi, hb, Nat.le_of_not_gt h₀]
        · have hi : ¬i - 2 ^ n < 2 ^ n := by omega
          simp [h₁, hi]
    · simp only [plane, h, if_false, Nat.testBit_or, Nat.testBit_shiftLeft, ih]
      rw [hp]
      by_cases h₀ : i < 2 ^ n
      · have h₁ : i < 2 ^ n + 2 ^ n := by omega
        simp [h₀, h₁, Nat.not_le_of_gt h₀]
      · by_cases h₁ : i < 2 ^ n + 2 ^ n
        · have hi : i - 2 ^ n < 2 ^ n := by omega
          have hj : (i - 2 ^ n).testBit j = i.testBit j := by
            rcases lt_or_gt_of_ne h with hlt | hgt
            · have he := Nat.testBit_two_pow_add_gt hlt (i - 2 ^ n)
              rw [show 2 ^ n + (i - 2 ^ n) = i by omega] at he
              exact he.symm
            · have hb : 2 ^ n + 2 ^ n ≤ 2 ^ j := by
                rw [← hp]
                exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
              rw [Nat.testBit_lt_two_pow (by omega : i - 2 ^ n < 2 ^ j),
                Nat.testBit_lt_two_pow (h₁.trans_le hb)]
          simp [h₀, h₁, hi, hj, Nat.le_of_not_gt h₀]
        · have hi : ¬i - 2 ^ n < 2 ^ n := by omega
          simp [h₀, h₁, hi]

private theorem xor_add {n k : Nat} (h : n.testBit k = false) :
    n ^^^ 2 ^ k = n + 2 ^ k := by
  induction k generalizing n with
  | zero =>
    cases n using Nat.bitCasesOn with
    | bit b n =>
      have hb : b = false := by simpa using h
      subst b
      change Nat.bit false n ^^^ 1 = Nat.bit false n + 1
      rw [show (1:Nat) = Nat.bit true 0 by decide, Nat.xor_bit]
      simp only [Bool.false_bne, Nat.xor_zero, Nat.bit, cond_true, cond_false]
  | succ k ih =>
    cases n using Nat.bitCasesOn with
    | bit b n =>
      have hb : n.testBit k = false := by simpa only [Nat.testBit_bit_succ] using h
      have hp : 2 ^ (k + 1) = Nat.bit false (2 ^ k) := by
        rw [pow_succ]
        simp only [Nat.bit, cond_false, Nat.mul_comm]
      rw [hp, Nat.xor_bit, Bool.bne_false, ih hb]
      cases b <;> simp only [Nat.bit, cond_true, cond_false] <;> omega

private theorem xor_sub {n k : Nat} (h : n.testBit k = true) :
    n ^^^ 2 ^ k = n - 2 ^ k := by
  have hz : (n ^^^ 2 ^ k).testBit k = false := by simp [h]
  have ha := xor_add hz
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at ha
  omega

def swapCode (a b m : Nat) : Nat :=
  if m.testBit a = m.testBit b then m else (m ^^^ 2 ^ a) ^^^ 2 ^ b

theorem swapCode_bit (a b m e : Nat) (hab : a < b) :
    (swapCode a b m).testBit e = m.testBit (if e = a then b else if e = b then a else e) := by
  have hne := ne_of_lt hab
  by_cases hea : e = a
  · subst e
    cases ha : m.testBit a <;> cases hb : m.testBit b <;>
      simp [swapCode, ha, hb, hne.symm]
  · by_cases heb : e = b
    · subst e
      cases ha : m.testBit a <;> cases hb : m.testBit b <;>
        simp [swapCode, ha, hb, hne, hne.symm]
    · by_cases heq : m.testBit a = m.testBit b <;>
        simp [swapCode, heq, hea, heb, Ne.symm hea, Ne.symm heb]

private theorem swapCode_up {a b m : Nat} (h : a < b)
    (ha : m.testBit a = true) (hb : m.testBit b = false) :
    swapCode a b m = m + (2 ^ b - 2 ^ a) := by
  have hz : (m ^^^ 2 ^ a).testBit b = false := by
    simp [hb, Nat.testBit_two_pow_of_ne (ne_of_lt h)]
  have h₁ := Nat.ge_two_pow_of_testBit ha
  have h₂ : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right Nat.zero_lt_two h.le
  simp only [swapCode, ha, hb, Bool.true_eq_false, if_false]
  rw [xor_add hz, xor_sub ha]
  omega

private theorem swapCode_down {a b m : Nat} (h : a < b)
    (ha : m.testBit a = false) (hb : m.testBit b = true) :
    swapCode a b m = m - (2 ^ b - 2 ^ a) := by
  have hz : (m ^^^ 2 ^ a).testBit b = true := by
    simp [hb, Nat.testBit_two_pow_of_ne (ne_of_lt h)]
  have h₁ := Nat.ge_two_pow_of_testBit hb
  have h₂ : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right Nat.zero_lt_two h.le
  simp only [swapCode, ha, hb, Bool.false_eq_true, if_false]
  rw [xor_sub hz, xor_add ha]
  omega

private def difference (x y : Nat) : Nat := x ^^^ (x &&& y)

private theorem difference_bit (x y i : Nat) :
    (difference x y).testBit i = (x.testBit i && !(y.testBit i)) := by
  rw [difference, Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> rfl

def swapLabels (n a b labels : Nat) : Nat :=
  let lower := plane a n
  let upper := plane b n
  let delta := 2 ^ b - 2 ^ a
  difference labels (lower ^^^ upper) |||
    (difference (labels &&& lower) upper <<< delta) |||
      (difference (labels &&& upper) lower >>> delta)

theorem swapLabels_sound (n a b labels i : Nat) (hab : a < b) (hi : i < 2 ^ n)
    (h : (swapLabels n a b labels).testBit i = true) :
    ∃ source < 2 ^ n, labels.testBit source = true ∧ swapCode a b source = i := by
  unfold swapLabels at h
  simp only [Nat.testBit_or, difference_bit, Nat.testBit_xor, Nat.testBit_and,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight, plane_bit, Bool.or_eq_true,
    Bool.and_eq_true] at h
  rcases h with (⟨member, hs⟩ | ⟨hdelta, ⟨⟨member, hs, ha⟩, hn⟩⟩) |
    ⟨⟨member, hs, hb⟩, hn⟩
  · have he : i.testBit a = i.testBit b := by
      simpa [hi] using hs
    exact ⟨i, hi, member, by simp [swapCode, he]⟩
  · have hs' : i - (2 ^ b - 2 ^ a) < 2 ^ n := of_decide_eq_true hs
    have hb : (i - (2 ^ b - 2 ^ a)).testBit b = false := by simpa [hs'] using hn
    refine ⟨_, hs', member, (swapCode_up hab ha hb).trans ?_⟩
    have hh : 2 ^ b - 2 ^ a ≤ i := of_decide_eq_true hdelta
    omega
  · have hs' : (2 ^ b - 2 ^ a) + i < 2 ^ n := of_decide_eq_true hs
    have ha : ((2 ^ b - 2 ^ a) + i).testBit a = false := by simpa [hs'] using hn
    refine ⟨_, hs', member, (swapCode_down hab ha hb).trans ?_⟩
    omega

abbrev EdgeSwap := Nat × Nat

def swapIndex (pair : EdgeSwap) (e : Nat) : Nat :=
  if e = pair.1 then pair.2 else if e = pair.2 then pair.1 else e

def moveCode : List EdgeSwap → Nat → Nat
  | [], mask => mask
  | (a,b) :: rest, mask => moveCode rest (swapCode a b mask)

def moveLabels (n : Nat) : List EdgeSwap → Nat → Nat
  | [], state => state
  | (a,b) :: rest, state => moveLabels n rest (swapLabels n a b state)

theorem moveCode_bit (pairs : List EdgeSwap) (ordered : ∀ p ∈ pairs, p.1 < p.2)
    (mask e : Nat) :
    (moveCode pairs mask).testBit e = mask.testBit (pairs.foldr swapIndex e) := by
  induction pairs generalizing mask with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨a,b⟩ := p
    have ht : ∀ p ∈ rest, p.1 < p.2 := fun p hp => ordered p (List.mem_cons_of_mem _ hp)
    rw [moveCode, ih ht, swapCode_bit _ _ _ _ (ordered (a,b) List.mem_cons_self)]
    rfl

theorem moveLabels_sound (n : Nat) (pairs : List EdgeSwap) (ordered : ∀ p ∈ pairs, p.1 < p.2)
    (state mask : Nat) (hm : mask < 2 ^ n) (h : (moveLabels n pairs state).testBit mask = true) :
    ∃ m < 2 ^ n, state.testBit m = true ∧ moveCode pairs m = mask := by
  induction pairs generalizing state with
  | nil => exact ⟨mask, hm, h, rfl⟩
  | cons p rest ih =>
    obtain ⟨a,b⟩ := p
    have ht : ∀ p ∈ rest, p.1 < p.2 := fun p hp => ordered p (List.mem_cons_of_mem _ hp)
    obtain ⟨m, hmb, hms, hr⟩ := ih ht (swapLabels n a b state) h
    obtain ⟨m', hmb', hms', hstep⟩ := swapLabels_sound n a b state m
      (ordered (a,b) List.mem_cons_self) hmb hms
    exact ⟨m', hmb', hms', by simp only [moveCode, hstep, hr]⟩

def adjacent (j : Fin 5) : SixPermutations := Equiv.swap j.castSucc j.succ

def swaps (j : Fin 5) : List EdgeSwap :=
  [[(1,5),(2,6),(3,7),(4,8)], [(0,1),(6,9),(7,10),(8,11)],
   [(1,2),(5,6),(10,12),(11,13)], [(2,3),(6,7),(9,10),(13,14)],
   [(3,4),(7,8),(10,11),(12,13)]][j.val]

private theorem swaps_ordered : ∀ j, ((swaps j).all fun p => p.1 < p.2) = true := by decide

private theorem swaps_index : ∀ (j : Fin 5) (u v : Fin 6), u ≠ v →
    (swaps j).foldr swapIndex (edgeBitIndex u v) = edgeBitIndex (adjacent j u) (adjacent j v) := by
  decide

theorem movedHost_eq (j : Fin 5) (mask : Nat) :
    graphOfMask (moveCode (swaps j) mask) = relabelHost (adjacent j) (graphOfMask mask) := by
  have ordered (p : EdgeSwap) (hp : p ∈ swaps j) : p.1 < p.2 :=
    of_decide_eq_true (List.all_eq_true.mp (swaps_ordered j) _ hp)
  ext u v
  by_cases h : u = v
  · subst v
    simp
  · have hswap : (adjacent j).symm = adjacent j := Equiv.symm_swap _ _
    have hinj := (adjacent j).injective.ne h
    change (u ≠ v ∧ (moveCode (swaps j) mask).testBit (edgeBitIndex u v) = true) ↔
      ((adjacent j).symm u ≠ (adjacent j).symm v ∧
        mask.testBit (edgeBitIndex ((adjacent j).symm u) ((adjacent j).symm v)) = true)
    rw [moveCode_bit (swaps j) ordered, swaps_index j u v h, hswap]
    exact ⟨fun hu => ⟨hinj, hu.2⟩, fun hu => ⟨h, hu.2⟩⟩

def labelSet : List Nat → Nat
  | [] => 0
  | mask :: rest => (1 <<< mask) ||| labelSet rest

theorem labelSet_bit (labels : List Nat) (mask : Nat) :
    (labelSet labels).testBit mask = true ↔ mask ∈ labels := by
  induction labels with
  | nil => simp [labelSet]
  | cons first rest ih =>
    rw [labelSet, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, Nat.shiftLeft_eq,
      Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
    exact or_congr eq_comm Iff.rfl

def expand (state : Nat) : Nat :=
  (List.ofFn (fun j : Fin 5 => moveLabels 15 (swaps j) state)).foldr (· ||| ·) state

private theorem bit_foldr_or (base mask : Nat) (adds : List Nat) :
    (adds.foldr (· ||| ·) base).testBit mask = true ↔
      base.testBit mask = true ∨ ∃ layer ∈ adds, layer.testBit mask = true := by
  induction adds with
  | nil => simp
  | cons layer rest ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (head | original | ⟨more, hm, hb⟩)
      · exact Or.inr ⟨layer, List.mem_cons_self, head⟩
      · exact Or.inl original
      · exact Or.inr ⟨more, List.mem_cons_of_mem _ hm, hb⟩
    · rintro (original | ⟨someLayer, hm, hb⟩)
      · exact Or.inr (Or.inl original)
      · rcases List.mem_cons.mp hm with rfl | hh
        · exact Or.inl hb
        · exact Or.inr (Or.inr ⟨someLayer, hh, hb⟩)

def closure (labels : List Nat) : Nat → Nat
  | 0 => labelSet labels
  | k+1 => expand (closure labels k)

theorem closure_sound (labels : List Nat) (rounds mask : Nat) (valid : mask < 32768)
    (accepted : (closure labels rounds).testBit mask = true) :
    ∃ rep ∈ labels, ∃ p : SixPermutations, relabelHost p (graphOfMask rep) = graphOfMask mask := by
  induction rounds generalizing mask with
  | zero => exact ⟨mask, (labelSet_bit labels mask).mp accepted, 1,
      one_smul SixPermutations (graphOfMask mask)⟩
  | succ k ih =>
    rw [closure, expand, bit_foldr_or] at accepted
    rcases accepted with original | ⟨layer, hLayer, hmem⟩
    · exact ih mask valid original
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hLayer
      have ordered (p : EdgeSwap) (hp : p ∈ swaps j) : p.1 < p.2 :=
        of_decide_eq_true (List.all_eq_true.mp (swaps_ordered j) _ hp)
      obtain ⟨m, hm, hprev, hcode⟩ := moveLabels_sound 15 (swaps j) ordered
        (closure labels k) mask (by simpa only [show (2:Nat)^15 = 32768 by decide] using valid) hmem
      obtain ⟨rep, hr, p, hp⟩ := ih m
        (by simpa only [show (2:Nat)^15 = 32768 by decide] using hm) hprev
      refine ⟨rep, hr, adjacent j * p, ?_⟩
      change (adjacent j * p) • graphOfMask rep = _
      rw [mul_smul]
      change relabelHost (adjacent j) (relabelHost p (graphOfMask rep)) = _
      rw [hp, ← movedHost_eq, hcode]

theorem covers (labels : List Nat) (rounds : Nat)
    (accepted : closure labels rounds = (1 <<< 32768) - 1) (mask : Nat) (valid : mask < 32768) :
    ∃ rep ∈ labels, ∃ p : SixPermutations, relabelHost p (graphOfMask rep) = graphOfMask mask := by
  apply closure_sound labels rounds mask valid
  rw [accepted, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact valid

end Jacobson.Certificate.UniversalLower.Catalog.Bitset

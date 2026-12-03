import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Fin

namespace Jacobson.Certificate.Relabeling

open scoped BigOperators

noncomputable section

variable {G A M : Type*} [Group G] [Fintype G] [Fintype A] [MulAction G A]

local instance orbitFintype (a : A) : Fintype (MulAction.orbit G a) :=
  Fintype.ofFinite _

local instance stabilizerFintype (a : A) : Fintype (MulAction.stabilizer G a) :=
  Fintype.ofFinite _

local instance quotientFintype : Fintype (MulAction.orbitRel.Quotient G A) :=
  Fintype.ofFinite _

private def toOrbit (a : A) (g : G) : MulAction.orbit G a :=
  ⟨g • a, MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩⟩

/-- The permutations producing one labeled representative form a coset of
the stabilizer. Their number is independent of the chosen labeling. -/
private def fiberEquiv (a : A) (b : MulAction.orbit G a) :
    {g : G // toOrbit a g = b} ≃ MulAction.stabilizer G a := by
  obtain ⟨g₀, hg₀⟩ := Classical.indefiniteDescription _ (MulAction.mem_orbit_iff.mp b.property)
  refine {
    toFun := fun g => ⟨g₀⁻¹ * g.val, ?_⟩
    invFun := fun h => ⟨g₀ * h.val, ?_⟩
    left_inv := ?_
    right_inv := ?_
  }
  · rw [MulAction.mem_stabilizer_iff, mul_smul]
    have hg : g.val • a = b.val := congrArg Subtype.val g.property
    rw [hg, ← hg₀, inv_smul_smul]
  · apply Subtype.ext
    change (g₀ * h.val) • a = b.val
    rw [mul_smul, MulAction.mem_stabilizer_iff.mp h.property, hg₀]
  · intro g
    apply Subtype.ext
    simp
  · intro h
    apply Subtype.ext
    simp

private theorem sum_over_permutations (a : A) (f : A → Real) :
    (∑ g : G, f (g • a)) =
      (Fintype.card (MulAction.stabilizer G a) : Real) *
        ∑ b : MulAction.orbit G a, f b.val := by
  classical
  have fibers := Fintype.sum_fiberwise' (toOrbit (G := G) a) (fun b => f b.val)
  calc
    (∑ g : G, f (g • a)) = ∑ b : MulAction.orbit G a,
        ∑ _g : {g : G // toOrbit a g = b}, f b.val := fibers.symm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      simp [Fintype.card_congr (fiberEquiv a b)]

variable [Fintype M] [MulAction G M]

/-- A representative-host evaluation using the orbit population times
every permutation equals the sum over labeled hosts times the group size.
The inverse permutation transports monomials back to the representative. -/
theorem relabeled_host_sum (a : A) (coefficient moment : A → M → Real)
    (invariant : ∀ (g : G) (host : A) (m : M), moment (g • host) (g • m) = moment host m) :
    (Fintype.card (MulAction.orbit G a) : Real) *
        (∑ g : G, ∑ m : M, coefficient (g • a) m * moment a (g⁻¹ • m)) =
      (Fintype.card G : Real) *
        (∑ b : MulAction.orbit G a, ∑ m : M, coefficient b.val m * moment b.val m) := by
  classical
  have rewriteMoment (g : G) (m : M) : moment a (g⁻¹ • m) = moment (g • a) m := by
    simpa only [smul_inv_smul] using (invariant g a (g⁻¹ • m)).symm
  simp_rw [rewriteMoment]
  rw [sum_over_permutations a (fun b => ∑ m : M, coefficient b m * moment b m),
    ← mul_assoc, ← Nat.cast_mul, MulAction.card_orbit_mul_card_stabilizer_eq_card_group G a]

private def orbitPartition (representative : MulAction.orbitRel.Quotient G A → A)
    (valid : Function.LeftInverse Quotient.mk'' representative) :
    A ≃ Σ q : MulAction.orbitRel.Quotient G A, MulAction.orbit G (representative q) :=
  (MulAction.selfEquivSigmaOrbits' G A).trans <|
    Equiv.sigmaCongrRight fun q =>
      Equiv.setCongr (MulAction.orbitRel.Quotient.orbit_eq_orbit_out q valid)

omit [Fintype G] [Fintype A] in
private theorem orbitPartition_val
    (representative : MulAction.orbitRel.Quotient G A → A)
    (valid : Function.LeftInverse Quotient.mk'' representative) (a : A) :
    ((orbitPartition representative valid a).2 : A) = a := rfl

/-- The global identity over a catalog that contains one representative of
each orbit. Each host coefficient is evaluated on its labeled moments. -/
theorem relabeled_catalog_sum
    (representative : MulAction.orbitRel.Quotient G A → A)
    (valid : Function.LeftInverse Quotient.mk'' representative)
    (coefficient moment : A → M → Real)
    (invariant : ∀ (g : G) (a : A) (m : M), moment (g • a) (g • m) = moment a m) :
    (∑ q : MulAction.orbitRel.Quotient G A,
        (Fintype.card (MulAction.orbit G (representative q)) : Real) *
          ∑ g : G, ∑ m : M, coefficient (g • representative q) m *
            moment (representative q) (g⁻¹ • m)) =
      (Fintype.card G : Real) * ∑ a : A, ∑ m : M, coefficient a m * moment a m := by
  classical
  simp_rw [relabeled_host_sum _ coefficient moment invariant]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.sum_sigma']
  let partition := orbitPartition representative valid
  have h := Equiv.sum_comp partition
    (fun x => ∑ m : M, coefficient x.2.val m * moment x.2.val m)
  simpa only [Function.comp_apply, partition, orbitPartition_val] using h.symm

theorem six_vertex_permutations : Fintype.card (Equiv.Perm (Fin 6)) = 720 := by
  rw [Fintype.card_perm]
  decide

end

section Six

abbrev SixHosts := SimpleGraph (Fin 6)
abbrev SixPermutations := Equiv.Perm (Fin 6)
abbrev SixMonomial (degree : Nat) := Fin degree → Sym2 (Fin 6)

/-- A labeled host is specified by its red graph. Relabeling preserves
adjacency and thus relabels the complementary blue graph as well. -/
def relabelHost (permutation : SixPermutations) (host : SixHosts) : SixHosts :=
  host.comap permutation.symm

instance sixHostAction : MulAction SixPermutations SixHosts where
  smul := relabelHost
  one_smul host := by ext u v; rfl
  mul_smul g h host := by ext u v; rfl

def relabelMonomial {degree : Nat} (permutation : SixPermutations)
    (monomial : SixMonomial degree) : SixMonomial degree :=
  fun i => Sym2.map permutation (monomial i)

instance sixMonomialAction (degree : Nat) :
    MulAction SixPermutations (SixMonomial degree) where
  smul := relabelMonomial
  one_smul m := by
    funext i
    exact congrFun Sym2.map_id (m i)
  mul_smul g h m := by
    funext i
    change Sym2.map (g ∘ h) (m i) = Sym2.map g (Sym2.map h (m i))
    exact (Sym2.map_map (m i)).symm

theorem sixHost_smul (g : SixPermutations) (a : SixHosts) :
    g • a = relabelHost g a := rfl

theorem sixMonomial_smul (degree : Nat) (g : SixPermutations) (m : SixMonomial degree) :
    g • m = relabelMonomial g m := rfl

noncomputable local instance sixCatalogFintype :
    Fintype (MulAction.orbitRel.Quotient SixPermutations SixHosts) :=
  Fintype.ofFinite _

noncomputable local instance sixOrbitFintype (a : SixHosts) :
    Fintype (MulAction.orbit SixPermutations a) :=
  Fintype.ofFinite _

open scoped BigOperators

/-- The exact factor for the six-point certificate is 720. This instance
uses undirected edge pairs and works in any fixed monomial degree. -/
theorem relabeled_six_catalog_sum (degree : Nat)
    (representative : MulAction.orbitRel.Quotient SixPermutations SixHosts → SixHosts)
    (valid : Function.LeftInverse Quotient.mk'' representative)
    (coefficient moment : SixHosts → SixMonomial degree → Real)
    (invariant : ∀ (g : SixPermutations) (a : SixHosts) (m : SixMonomial degree),
      moment (relabelHost g a) (relabelMonomial g m) = moment a m) :
    (∑ q : MulAction.orbitRel.Quotient SixPermutations SixHosts,
        (Fintype.card (MulAction.orbit SixPermutations (representative q)) : Real) *
          ∑ g : SixPermutations, ∑ m : SixMonomial degree,
            coefficient (relabelHost g (representative q)) m *
              moment (representative q) (relabelMonomial g⁻¹ m)) =
      (720 : Real) * ∑ a : SixHosts, ∑ m : SixMonomial degree, coefficient a m * moment a m := by
  have h := relabeled_catalog_sum (G := SixPermutations) representative valid
    coefficient moment invariant
  simpa only [six_vertex_permutations, Nat.cast_ofNat, sixHost_smul, sixMonomial_smul] using h

end Six

section LabelledAverage

open scoped BigOperators

variable {Sample Host Monomial : Type*} [Fintype Sample] [Fintype Host] [Fintype Monomial]

/-- The labeled moment restricts sampling to the specified host. -/
noncomputable def labelledMoment (probability : Sample → Real) (host : Sample → Host)
    (weight : Sample → Monomial → Real) (label : Host) (monomial : Monomial) : Real := by
  classical
  exact ∑ sample : Sample, if host sample = label then probability sample * weight sample monomial else 0

/-- Summing over labeled hosts evaluates the score in the same sample. -/
theorem labelled_score_sum (probability : Sample → Real) (host : Sample → Host)
    (weight : Sample → Monomial → Real) (coefficient : Host → Monomial → Real) :
    (∑ label : Host, ∑ monomial : Monomial,
      coefficient label monomial * labelledMoment probability host weight label monomial) =
      ∑ sample : Sample, probability sample *
        ∑ monomial : Monomial, coefficient (host sample) monomial * weight sample monomial := by
  classical
  let score (label : Host) (monomial : Monomial) (sample : Sample) :=
    if host sample = label then
      coefficient label monomial * (probability sample * weight sample monomial) else 0
  calc
    _ = ∑ label : Host, ∑ monomial : Monomial, ∑ sample : Sample, score label monomial sample := by
      simp [labelledMoment, score, Finset.mul_sum, mul_ite]
    _ = ∑ label : Host, ∑ sample : Sample, ∑ monomial : Monomial, score label monomial sample := by
      apply Finset.sum_congr rfl
      intro label _
      rw [Finset.sum_comm]
    _ = ∑ sample : Sample, ∑ label : Host, ∑ monomial : Monomial, score label monomial sample :=
      Finset.sum_comm
    _ = ∑ sample : Sample, ∑ monomial : Monomial, ∑ label : Host, score label monomial sample := by
      apply Finset.sum_congr rfl
      intro sample _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro sample _
      rw [Finset.mul_sum]
      simp [score, mul_left_comm]

end LabelledAverage

end Jacobson.Certificate.Relabeling

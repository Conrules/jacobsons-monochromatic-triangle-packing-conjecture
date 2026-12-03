import Jacobson.EffectiveSupportVarianceOrbit
import Jacobson.CertificateHostCatalogue

namespace Jacobson.Certificate

open Sampling Relabeling Local
open scoped BigOperators

namespace Sampling

open MeasureTheory
open EffectiveSupport.Sampling

noncomputable local instance massClassFintype : Fintype HostClass := Fintype.ofFinite _

/-- The list of ordinary host representatives has total mass one on the
actual color-symmetrized moments, including self-complementary classes. -/
theorem class_mass_total {Ω : Type*} [MeasurableSpace Ω]
    {K : DecoratedSampler Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ}
    (h : FeasibleDecoratedModel μ q K.color K.weight) (C : CompleteHostCatalogue) :
    (C.masks.map (fun m => coordinateMoment (classMoment K μ) ⟨m,[]⟩)).sum = 1 := by
  let r (a : HostClass) := graphOfMask (C.representativeMask a)
  let one : (Slot → Ω) → ℝ := fun _ => 1
  have hi : Integrable one (Measure.pi fun _ : Slot => μ) := integrable_const _
  have hinv (g : SixPermutations) : (fun u => one (permuteDraw g u)) =ᵐ[Measure.pi fun _ : Slot => μ] one :=
    Filter.Eventually.of_forall (fun _ => rfl)
  have h₁ := invariant_score_orbit_sum h r C.rep_valid one hi hinv
  have h₂ := invariant_score_orbit_sum (Cost.UniversalLower.swap_feasible h) r C.rep_valid one hi hinv
  rw [C.sum_representatives]
  have he (a : HostClass) : coordinateMoment (classMoment K μ) ⟨C.representativeMask a,[]⟩ =
      ((orbitCard (r a):ℝ)*scoreIntegral K μ (r a) one+
        (orbitCard (r a):ℝ)*scoreIntegral K.swap μ (r a) one)/2 := by
    have e := evaluate_classMoment K μ (C.representativeMask a) [([],1)]
    simp only [evaluateHostPolynomial,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,
      Int.cast_one,one_mul,add_zero,polynomialValue_cons,monomialValue,List.prod_nil,polynomialValue_nil]
      at e
    change _ = (orbitCard (r a):ℝ)*((scoreIntegral K μ (r a) one+scoreIntegral K.swap μ (r a) one)/2) at e
    rw [e]
    ring
  rw [Finset.sum_congr rfl (fun a _ => he a),← Finset.sum_div,Finset.sum_add_distrib,h₁,h₂]
  simp [one]

end Sampling

namespace Orbits

/-- The integer transports record how each weight-zero monomial of the
original catalogue becomes one of the two empty monomials in a group. -/
def GroupMap.massPlanCheck (g : GroupMap) : Bool :=
  g.constant.length == 2 &&
    (g.constant.map (fun s => s.term.key.mask) == g.sources.map RawHost.mask) &&
    g.constant.all (fun s => s.term.key.monomial.isEmpty)

private theorem GroupMap.massPair (g : GroupMap) (value : MomentFunction)
    (hinv : Invariant value) (hcheck : g.check = true)
    (hplan : g.massPlanCheck = true) :
    ((g.sources.map RawHost.mask).map (fun m => value ⟨m,[]⟩)).sum = 2*g.mass value := by
  have hConst := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcheck).1
  have hOrder := Bool.and_eq_true_iff.mp hConst.1
  have htr := (Bool.and_eq_true_iff.mp hOrder.1).2
  have hca := hConst.2
  have ⟨hPair,hnil⟩ := Bool.and_eq_true_iff.mp hplan
  have ⟨hlen',hkeys'⟩ := Bool.and_eq_true_iff.mp hPair
  have hlen : g.constant.length = 2 := beq_iff_eq.mp hlen'
  have hkeys : g.constant.map (fun s => s.term.key.mask) = g.sources.map RawHost.mask :=
    beq_iff_eq.mp hkeys'
  rw [← hkeys,List.map_map]
  have he (s : Step) (hs : s ∈ g.constant) : value ⟨s.term.key.mask,[]⟩ = g.mass value := by
    have h := g.cell_term value hinv htr [] s (List.all_eq_true.mp hca s hs)
    have hnil' : s.term.key.monomial = [] := by
      have he := List.all_eq_true.mp hnil s hs
      cases h : s.term.key.monomial <;> simp_all
    have hk : s.term.key = ⟨s.term.key.mask,[]⟩ := by
      cases hkey : s.term.key with
      | mk mask monomials =>
        have hEmpty : monomials = [] := by simpa only [hkey] using hnil'
        simp only [hEmpty]
    exact hk ▸ h
  have eh : g.constant.map ((fun m => value ⟨m,[]⟩) ∘ fun s => s.term.key.mask) =
      g.constant.map (fun _ => g.mass value) := by
    apply List.map_congr_left
    intro s hs
    exact he s hs
  rw [eh]
  simp [hlen]
  ring

theorem true_mass_twice (groups : List GroupMap) (value : MomentFunction)
    (hinv : Invariant value) (hcheck : groups.all GroupMap.check = true)
    (hplans : groups.all GroupMap.massPlanCheck = true) :
    ((groups.flatMap (fun g => g.sources.map RawHost.mask)).map (fun m => value ⟨m,[]⟩)).sum =
      2*sumMass (groups.map GroupMap.orbit) (groupMass groups value) := by
  rw [sumMass_eq]
  induction groups with
  | nil => simp
  | cons g tail ih =>
    have ⟨hg,ht⟩ := Bool.and_eq_true_iff.mp hcheck
    have ⟨hp,ht'⟩ := Bool.and_eq_true_iff.mp hplans
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    rw [g.massPair value hinv hg hp,ih ht ht']
    ring

#print axioms class_mass_total
#print axioms true_mass_twice

end Orbits
end Jacobson.Certificate

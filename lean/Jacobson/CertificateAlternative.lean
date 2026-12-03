import Jacobson.FiniteSampler

/-! A finite alternative for the universal certificate, preceding any use of
decorated compactness. The alternative keeps the actual capped LP witnesses
and produces both fees on the identical, affinely padded coloring. -/

namespace Jacobson.CertificateAlternative

open FiniteEmbedding FiniteModel Certificate Certificate.Sampling MeasureTheory
open EffectiveSupport.Sampling

noncomputable abbrev target : ℝ := 19999651/200000000

def PackAt (n : ℕ) (χ : Coloring (Fin n)) (a : ℝ) : Prop :=
  ∃ c : Color, ∃ x : Triangle (Fin n) → ℝ, IsFractionalPacking χ c x ∧
    a/2 * (n:ℝ)^2 - n/2 ≤ packingMass x

theorem packing_or_joint_padding {n : ℕ} (hn : 0 < n) (χ : Coloring (Fin n))
    (a : ℝ) (ha : a ≤ 1/6) :
    PackAt n χ a ∨ ∃ C : TwoCovers n, C.coloring = χ ∧
      ∃ s : Color → ℝ, ∃ hs : ∀ c, s c ∈ Set.Icc (0:ℝ) 1,
        ∀ c, ((ofCovers hn C).pad s hs).fee c = a := by
  classical
  by_cases hit : PackAt n χ a
  · exact Or.inl hit
  right
  obtain ⟨xr,wr,hr,cr,er,capr⟩ := exists_optimal_packing_cover χ .red
  obtain ⟨xb,wb,hb,cb,eb,capb⟩ := exists_optimal_packing_cover χ .blue
  let C : TwoCovers n := ⟨χ,wr,wb,cr,cb,capr,capb⟩
  have r : coverMass wr < a/2*(n:ℝ)^2-n/2 := by
    rw [← er]
    exact lt_of_not_ge (fun h => hit ⟨.red,xr,hr,h⟩)
  have b : coverMass wb < a/2*(n:ℝ)^2-n/2 := by
    rw [← eb]
    exact lt_of_not_ge (fun h => hit ⟨.blue,xb,hb,h⟩)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl (c : Color) : (ofCovers hn C).fee c ≤ a := by
    rw [ofCovers_fee,div_le_iff₀ (sq_pos_of_pos hn')]
    cases c <;> simp only [C,FiniteEmbedding.TwoCovers.colorFunction,if_true,reduceCtorEq,if_false,
      mul_one,mul_zero,add_zero] <;> nlinarith only [r,b,hn']
  exact ⟨C,rfl,(ofCovers hn C).exists_joint_padding hl ha⟩

/-- A failure of the explicit finite bound at c₀ yields a feasible discrete
kernel with exactly the certificate's two costs and with its actual
signed disjoint-edge polynomial having expectation zero. -/
theorem universal_certificate_alternative {n : ℕ} (hn : 0 < n) (χ : Coloring (Fin n)) :
    PackAt n χ target ∨ ∃ M : FiniteModel (Fin n),
      FeasibleDecoratedModel M.seedMeasure 1 M.sampler.color M.sampler.weight ∧
      (∀ c, (∫ v, edgeFee M.sampler c v ∂seedLaw M.seedMeasure FeeSlot) = target) ∧
      (∫ u, polynomialValue (fun p => M.sampler.weight (fullSeed u p))
        (Cost.hostPolynomial Cost.UniversalLower.table Cost.UniversalLower.signedWeight
          Cost.UniversalLower.numerator Cost.UniversalLower.denominator (hostMask M.sampler u))
        ∂seedLaw M.seedMeasure Slot) = 0 := by
  rcases packing_or_joint_padding hn χ target (by norm_num [target]) with hit|⟨C,_,s,hs,hc⟩
  · exact Or.inl hit
  · let M := (ofCovers hn C).pad s hs
    have hf (c : Bool) := (M.sampler_edge_fee c).trans (hc _)
    exact Or.inr ⟨M,M.sampler_feasible,hf,Cost.UniversalLower.signed_fee_total_zero M.sampler M.seedMeasure hf⟩

end Jacobson.CertificateAlternative

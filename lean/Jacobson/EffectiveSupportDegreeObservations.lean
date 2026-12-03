import Jacobson.EffectiveSupportPaddedDegree

namespace Jacobson.StationaryDegree

open Set Filter FiniteModel MomentLimit StationaryReduction FlagSampling
open EffectiveSupport.Sampling
open scoped Topology BigOperators

/-- The outward-rounded rational parameters used by the integer
stationarity rows. -/
noncomputable def certificateLower : ℝ := 495787/2500000
noncomputable def certificateUpper : ℝ := 201721/1000000
noncomputable def certificateEta : ℝ := 45329/1000000000000

theorem certificateDegree_rounding :
    certificateLower+1/100000000000000 ≤ lowerDegree ∧
    upperDegree+1/100000000000000 ≤ certificateUpper ∧
    degreeError*(2*spread*upperDegree+degreeError)+1/100000000000000 ≤ certificateEta := by
  norm_num [certificateLower,certificateUpper,certificateEta,lowerDegree,upperDegree,
    degreeError,spread,Λ,a₀,c₀,max_def]

def CertificateRows (r b : ℝ) : Prop :=
  certificateLower ≤ r+b ∧ r+b ≤ certificateUpper ∧
    (r+b-certificateLower)*(r+b-certificateUpper) ≤ 0 ∧
    (r+b-1/5)^2-spread^2*(r-b)^2 ≤ certificateEta

/-- Strict outward rounding absorbs the finite-sequence error on one
tail. Thus all four original rounded degree rows hold exactly there. -/
theorem eventually_certificate_degree_rows {S : ℕ → Example} {price : ℕ → ℝ}
    (P : SequencePadding S) {t θ : ℝ}
    (hlim : Tendsto (fun n => ((S n).model.bothFees,price n)) atTop (𝓝 ((t,t),θ)))
    (hstat : ∀ n, RowStationary (S n).model (price n))
    (hθ : θ ∈ Icc a₀ (1/2)) (ht : t ∈ Icc c₀ (1/10)) :
    ∀ᶠ n in atTop, ∀ x, 0 < (S n).model.vertexMass x →
      CertificateRows ((P.model n).rowFee .red x) ((P.model n).rowFee .blue x) := by
  have h := eventually_padded_degree_rows P hlim hstat hθ ht
    (ε := 1/100000000000000) (by norm_num)
  obtain ⟨hL,hU,hQ⟩ := certificateDegree_rounding
  filter_upwards [h] with n hrow x hx
  obtain ⟨hl,hu,_,hq⟩ := degreeViolation_le_iff.mp (hrow x hx)
  have hl' : certificateLower ≤ (P.model n).rowFee .red x+(P.model n).rowFee .blue x :=
    by linarith only [hL,hl]
  have hu' : (P.model n).rowFee .red x+(P.model n).rowFee .blue x ≤ certificateUpper :=
    by linarith only [hU,hu]
  exact ⟨hl',hu',mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl') (sub_nonpos.mpr hu'),
    by linarith only [hQ,hq]⟩

section IndependentAttachments

variable {V : Type} [Fintype V] (M : FiniteModel V)

private theorem expect_const' (a : ℝ) : expect M.vertexMass (fun _ => a) = a := by
  simp [FlagSampling.expect,← Finset.sum_mul,M.vertexMass_total]

private theorem expect_sub' (f g : V → ℝ) :
    expect M.vertexMass (fun y => f y-g y) = expect M.vertexMass f-expect M.vertexMass g := by
  simpa only [one_mul,neg_one_mul,← sub_eq_add_neg] using expect_linear M.vertexMass f g 1 (-1)

private theorem mean_linear (f g : V → V → ℝ) (a b : ℝ) :
    M.meanEdge (fun y z => a*f y z+b*g y z) = a*M.meanEdge f+b*M.meanEdge g := by
  unfold meanEdge
  simp_rw [expect_linear]

private theorem mean_add (f g : V → V → ℝ) :
    M.meanEdge (fun y z => f y z+g y z) = M.meanEdge f+M.meanEdge g := by
  simpa only [one_mul] using mean_linear M f g 1 1

private theorem mean_const_mul (a : ℝ) (f : V → V → ℝ) :
    M.meanEdge (fun y z => a*f y z) = a*M.meanEdge f := by
  simpa only [zero_mul,add_zero] using mean_linear M f (fun _ _ => 0) a 0

private theorem mean_product (f g : V → ℝ) :
    M.meanEdge (fun y z => f y*g z) = expect M.vertexMass f*expect M.vertexMass g := by
  have h (a : ℝ) : expect M.vertexMass (fun z => a*g z) = a*expect M.vertexMass g := by
    simpa only [zero_mul,add_zero] using expect_linear M.vertexMass g (fun _ => 0) a 0
  unfold meanEdge
  simp only [h]
  have hn (a : ℝ) : expect M.vertexMass (fun y => f y*a) = expect M.vertexMass f*a := by
    simp only [FlagSampling.expect,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    ring
  exact hn _

noncomputable def signedAttachmentWeight (x y : V) : ℝ :=
  M.colorWeight .red x y-M.colorWeight .blue x y

theorem signedAttachmentWeight_product (x y z : V) :
    signedAttachmentWeight M x y*signedAttachmentWeight M x z =
      (if M.color x y = M.color x z then (1:ℝ) else -1)*M.weight x y*M.weight x z := by
  cases h₁ : M.color x y <;> cases h₂ : M.color x z <;>
    simp [signedAttachmentWeight,FiniteModel.colorWeight,h₁,h₂]

private theorem mean_weight_first (x : V) :
    M.meanEdge (fun y _ => M.weight x y) = M.totalRowFee x := by
  unfold meanEdge
  simp only [expect_const']
  exact (M.totalRowFee_eq_expect_weight x).symm

private theorem mean_weight_second (x : V) :
    M.meanEdge (fun _ z => M.weight x z) = M.totalRowFee x := by
  unfold meanEdge
  rw [expect_const']
  exact (M.totalRowFee_eq_expect_weight x).symm

private theorem mean_signed (x : V) :
    expect M.vertexMass (signedAttachmentWeight M x) = M.rowFee .red x-M.rowFee .blue x :=
  expect_sub' M (M.colorWeight .red x) (M.colorWeight .blue x)

theorem lower_degree_row_mean (x : V) :
    expect M.vertexMass (fun y => certificateLower-M.weight x y) =
      certificateLower-M.totalRowFee x := by
  rw [expect_sub',expect_const',M.totalRowFee_eq_expect_weight]

theorem upper_degree_row_mean (x : V) :
    expect M.vertexMass (fun y => M.weight x y-certificateUpper) =
      M.totalRowFee x-certificateUpper := by
  rw [expect_sub',expect_const',M.totalRowFee_eq_expect_weight]

/-- The two incident weights in the spread row use independently
sampled attachments conditional on the same root vertex. -/
theorem spread_degree_row_mean (x : V) :
    M.meanEdge (fun y z => certificateLower*certificateUpper-
      (certificateLower+certificateUpper)/2*(M.weight x y+M.weight x z)+M.weight x y*M.weight x z) =
      (M.totalRowFee x-certificateLower)*(M.totalRowFee x-certificateUpper) := by
  let a := certificateLower*certificateUpper
  let b := -(certificateLower+certificateUpper)/2
  have he (y z : V) : a-(certificateLower+certificateUpper)/2*(M.weight x y+M.weight x z)+
      M.weight x y*M.weight x z = (1*a+b*(M.weight x y+M.weight x z))+M.weight x y*M.weight x z := by
    unfold b
    ring
  change M.meanEdge (fun y z => a-
    (certificateLower+certificateUpper)/2*(M.weight x y+M.weight x z)+M.weight x y*M.weight x z) = _
  simp only [he,mean_add,mean_const_mul,mean_weight_first,mean_weight_second,mean_product,one_mul,
    M.totalRowFee_eq_expect_weight x]
  have hc : M.meanEdge (fun _ _ => a)=a := by unfold meanEdge; simp only [expect_const']
  rw [hc]
  unfold a b
  ring

/-- The sign in the signed row is the product of the two attachment
color signs. Its conditional mean is the squared color-degree difference. -/
theorem signed_degree_row_mean (x : V) :
    M.meanEdge (fun y z => 1/25-certificateEta-(1/5)*(M.weight x y+M.weight x z)+
      (1-(if M.color x y=M.color x z then (1:ℝ) else -1)*spread^2)*M.weight x y*M.weight x z) =
      (M.totalRowFee x-1/5)^2-spread^2*(M.rowFee .red x-M.rowFee .blue x)^2-certificateEta := by
  let a : ℝ := 1/25-certificateEta
  let b : ℝ := -(1/5)
  have he (y z : V) : a-(1/5)*(M.weight x y+M.weight x z)+
      (1-(if M.color x y=M.color x z then (1:ℝ) else -1)*spread^2)*M.weight x y*M.weight x z =
      (1*a+b*(M.weight x y+M.weight x z))+
        (1*(M.weight x y*M.weight x z)+(-spread^2)*
          (signedAttachmentWeight M x y*signedAttachmentWeight M x z)) := by
    rw [signedAttachmentWeight_product]
    unfold b
    ring
  change M.meanEdge (fun y z => a-(1/5)*(M.weight x y+M.weight x z)+
    (1-(if M.color x y=M.color x z then (1:ℝ) else -1)*spread^2)*M.weight x y*M.weight x z) = _
  simp only [he,mean_add,mean_const_mul,mean_weight_first,mean_weight_second,mean_product,mean_signed,one_mul,
    M.totalRowFee_eq_expect_weight x]
  have hc : M.meanEdge (fun _ _ => a)=a := by unfold meanEdge; simp only [expect_const']
  rw [hc]
  unfold a b
  ring

end IndependentAttachments

#print axioms eventually_certificate_degree_rows
#print axioms spread_degree_row_mean
#print axioms signed_degree_row_mean

end Jacobson.StationaryDegree

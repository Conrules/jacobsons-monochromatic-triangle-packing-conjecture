import Mathlib.Tactic

/-! The exact geometry-to-normalized and conflict-corrected scalar rows.
The geometry premise comes from the local packing theorem, which is not
postulated as an unconditional fact about arbitrary covers here. -/
namespace Jacobson.Pentagon

theorem geometry3_unweighted_defect
    (b R : ℝ) (hb : 0 ≤ b)
    (hgeometry : 101 ≤ 1200000*b+634200*R) :
    (101/1268400 : ℝ) ≤ b+R/2 := by linarith

theorem normalized_anchor_from_defect
    (S b R η δ : ℝ)
    (hS : 0 ≤ S) (hR : 0 ≤ R) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hdefect : δ ≤ b+R/2)
    (hpartner : (1-η)*(1+b)+R/2 ≤ S) :
    1+δ ≤ S+(1+δ)*η := by
  by_cases hlarge : 1 ≤ η
  · nlinarith
  · have hp := mul_le_mul_of_nonneg_left hdefect
      (show (0 : ℝ) ≤ 1-η by linarith)
    have hr := mul_nonneg hη hR
    nlinarith

theorem normalized_geometry3_row
    (S b R W : ℝ)
    (hS : 0 ≤ S) (hb : 0 ≤ b) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hgeometry : 101 ≤ 1200000*b+634200*R)
    (hpartner : (1-W/2)*(1+b)+R/2 ≤ S) :
    2*(1268400+101)-(1268400+101)*W-2*1268400*S ≤ 0 := by
  have hd := geometry3_unweighted_defect b R hb hgeometry
  have hn := normalized_anchor_from_defect S b R (W/2) (101/1268400)
    hS hR (by positivity) (by norm_num) hd hpartner
  norm_num at hn
  linarith

theorem conflict_corrected_anchor
    (S Q W F δ : ℝ) (hδ : 0 ≤ δ)
    (hQ : Q ≤ W-(2/5)*F)
    (hnormalized : 1+δ ≤ S+(1+δ)*Q/2) :
    1+δ ≤ S+(1+δ)*W/2-(1+δ)*F/5 := by
  have hm := mul_le_mul_of_nonneg_left hQ (show 0 ≤ 1+δ by linarith)
  nlinarith

/-- Exactly the polynomial `conflict` row reconstructed by the
version-three independent certificate verifier. -/
theorem conflict_geometry3_row
    (S b R Q W F : ℝ)
    (hS : 0 ≤ S) (hb : 0 ≤ b) (hR : 0 ≤ R) (hQ0 : 0 ≤ Q)
    (hgeometry : 101 ≤ 1200000*b+634200*R)
    (hpartner : (1-Q/2)*(1+b)+R/2 ≤ S)
    (hQ : Q ≤ W-(2/5)*F) :
    5*(2*(1268400+101)-(1268400+101)*W-2*1268400*S)+
      2*(1268400+101)*F ≤ 0 := by
  have hd := geometry3_unweighted_defect b R hb hgeometry
  have hn := normalized_anchor_from_defect S b R (Q/2) (101/1268400)
    hS hR (by positivity) (by norm_num) hd hpartner
  have hn' : 1+(101/1268400 : ℝ) ≤ S+(1+(101/1268400 : ℝ))*Q/2 := by
    convert hn using 1 <;> ring
  have hc := conflict_corrected_anchor S Q W F (101/1268400) (by norm_num) hQ hn'
  norm_num at hc
  linarith

end Jacobson.Pentagon

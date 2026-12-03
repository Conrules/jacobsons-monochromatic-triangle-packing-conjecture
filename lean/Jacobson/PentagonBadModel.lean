import Jacobson.PentagonSamplingPairs
import Jacobson.PentagonGraphTransport
import Jacobson.PentagonSigmaModel
import Mathlib.Tactic

namespace Jacobson.Pentagon.BadModel
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

variable (P : Fin 5 → Type*) [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
variable (B : Type*) [Fintype B] [DecidableEq B]

abbrev Good := Σ i, P i
abbrev Vertex := Good P ⊕ B
abbrev Sample := ∀ i, P i

def colorBit : Color → Bool | .red => true | .blue => false
def templateColor (i j : Fin 5) : Color := if red i j then .red else .blue

theorem colorBit_eq_template (c : Color) (i j : Fin 5) :
    colorBit c = red i j ↔ c = templateColor i j := by
  cases hc : red i j <;> cases c <;> simp [colorBit,templateColor,hc]

def badGoodEdge (b : B) (i : Fin 5) (a : P i) : Edge (Vertex P B) :=
  pairEdge (Sum.inr b) (Sum.inl (Sigma.mk i a)) (by simp)

def samplePoint (x : Sample P) (i : Fin 5) : Vertex P B := Sum.inl (Sigma.mk i (x i))

theorem rootPair_ne (p : RootPair) : p.val.1 ≠ p.val.2 := by
  intro h
  have hv := congrArg Fin.val h
  exact (Nat.ne_of_lt p.property) hv

theorem samplePoint_injective (x : Sample P) : Function.Injective (samplePoint P B x) := by
  intro i j h
  exact congrArg Sigma.fst (Sum.inl.inj h)

def sampleEdge (x : Sample P) (p : RootPair) : Edge (Vertex P B) :=
  pairEdge (samplePoint P B x p.val.1) (samplePoint P B x p.val.2)
    (fun h => rootPair_ne p (samplePoint_injective P B x h))

theorem bad_not_mem_sampleEdge (b : B) (x : Sample P) (p : RootPair) :
    Sum.inr b ∉ (sampleEdge P B x p).val := by simp [sampleEdge,pairEdge,samplePoint]

def badTriangle (b : B) (x : Sample P) (p : RootPair) : Triangle (Vertex P B) :=
  edgeVertexTriangle (sampleEdge P B x p) (Sum.inr b) (bad_not_mem_sampleEdge P B b x p)

variable (χ : Coloring (Vertex P B))

def attachmentBits (b : B) (i : Fin 5) (a : P i) : Bool :=
  colorBit (χ (badGoodEdge P B b i a))

def attachmentWord (b : B) (x : Sample P) : Fin 5 → Bool :=
  FiniteSampling.sampleWord P (attachmentBits P B χ b) x

def validPair (x : Sample P) (p : RootPair) : Prop :=
  χ (sampleEdge P B x p) = templateColor p.val.1 p.val.2

instance validPairDecidable (x : Sample P) (p : RootPair) : Decidable (validPair P B χ x p) :=
  inferInstanceAs (Decidable (χ (sampleEdge P B x p) = templateColor p.val.1 p.val.2))

def matching (b : B) (x : Sample P) : Finset RootPair :=
  retainedPartnerMatching (attachmentWord P B χ b) (validPair P B χ) x

theorem matching_partner (b : B) (x : Sample P) (p : RootPair) (hp : p ∈ matching P B χ b x) :
    Partner (attachmentWord P B χ b x) p.val.1 p.val.2 := by
  exact (chosen_partner_matching_valid _).1 p (mem_filter.mp hp).1

theorem matching_valid (b : B) (x : Sample P) (p : RootPair) (hp : p ∈ matching P B χ b x) :
    χ (sampleEdge P B x p) = templateColor p.val.1 p.val.2 :=
  (mem_filter.mp hp).2

theorem matching_vertex_capacity (b : B) (x : Sample P) (i : Fin 5) :
    ((matching P B χ b x).filter (fun p => p.val.1 = i ∨ p.val.2 = i)).card ≤ 1 :=
  retained_matching_vertex_capacity _ _ x i

theorem matching_triangle_monochromatic (b : B) (x : Sample P)
    (p : RootPair) (hp : p ∈ matching P B χ b x) :
    Monochromatic χ (templateColor p.val.1 p.val.2) (badTriangle P B b x p) := by
  have hpartner := matching_partner P B χ b x p hp
  have hfirst : χ (badGoodEdge P B b p.val.1 (x p.val.1)) = templateColor p.val.1 p.val.2 :=
    (colorBit_eq_template _ _ _).mp hpartner.2.2
  have hsecond : χ (badGoodEdge P B b p.val.2 (x p.val.2)) = templateColor p.val.1 p.val.2 :=
    (colorBit_eq_template _ _ _).mp (hpartner.2.1.symm.trans hpartner.2.2)
  apply (monochromatic_edgeVertexTriangle_iff χ _ _ _ _).mpr
  refine ⟨matching_valid P B χ b x p hp,?_⟩
  intro v
  have hv : v.val = samplePoint P B x p.val.1 ∨ v.val = samplePoint P B x p.val.2 := by
    simpa [sampleEdge,pairEdge] using v.property
  rcases hv with hv | hv
  · have he : attachedCrossEdge (sampleEdge P B x p) (Sum.inr b)
        (bad_not_mem_sampleEdge P B b x p) v = badGoodEdge P B b p.val.1 (x p.val.1) := by
      apply Subtype.ext
      simp [attachedCrossEdge,badGoodEdge,pairEdge,hv,samplePoint]
    rw [he]
    exact hfirst
  · have he : attachedCrossEdge (sampleEdge P B x p) (Sum.inr b)
        (bad_not_mem_sampleEdge P B b x p) v = badGoodEdge P B b p.val.2 (x p.val.2) := by
      apply Subtype.ext
      simp [attachedCrossEdge,badGoodEdge,pairEdge,hv,samplePoint]
    rw [he]
    exact hsecond

abbrev selected (c : Color) (b : B) (x : Sample P) (p : RootPair) :=
  p ∈ matching P B χ b x ∧ templateColor p.val.1 p.val.2 = c

def badMass (s : ℝ) (c : Color) (b : B) (x : Sample P) (p : RootPair) : ℝ :=
  if selected P B χ c b x p then s*FiniteSampling.productWeight P (FiniteSampling.uniformCoordinate P) x else 0

theorem badMass_nonnegative (s : ℝ) (hs : 0 ≤ s) (c : Color) (b : B) (x : Sample P) (p : RootPair) :
    0 ≤ badMass P B χ s c b x p := by
  unfold badMass
  split_ifs
  · exact mul_nonneg hs (FiniteSampling.productWeight_nonnegative P _ (FiniteSampling.uniformCoordinate_nonnegative P) x)
  · exact le_rfl

theorem badMass_monochromatic (s : ℝ) (c : Color) (b : B) (x : Sample P)
    (p : RootPair) (h : 0 < badMass P B χ s c b x p) :
    Monochromatic χ c (badTriangle P B b x p) := by
  have hp : selected P B χ c b x p := by
    by_contra hn
    simp [badMass,hn] at h
  simpa [hp.2] using matching_triangle_monochromatic P B χ b x p hp.1

theorem badMass_color_sum (s : ℝ) (b : B) (x : Sample P) (p : RootPair) :
    badMass P B χ s .red b x p+badMass P B χ s .blue b x p =
      if p ∈ matching P B χ b x then s*FiniteSampling.productWeight P (FiniteSampling.uniformCoordinate P) x else 0 := by
  cases hc : templateColor p.val.1 p.val.2 <;> simp [badMass,selected,hc]

end
end Jacobson.Pentagon.BadModel

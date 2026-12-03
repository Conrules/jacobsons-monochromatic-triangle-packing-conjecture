import Jacobson.CertificateCompressedLocal
import Jacobson.CertificateRadixPolynomial

namespace Jacobson.Certificate.Local

open Orbits PackedGram Projected

/-- For 16-by-16 local matrices it is cheaper for the kernel to check
each dot product directly than to multiply very wide packed integers. -/
def SquareForm.checkDirect (form : SquareForm) : Bool :=
  (form.vectors.all fun row => row.vector.length == 16) &&
    (sumCoefficients 256 (form.vectors.map (RankVector.slice 0 16)) == form.matrix)

theorem SquareForm.checkDirect_sound (form : SquareForm) (accepted : form.checkDirect = true)
    {graph : String} {weight : Nat → Real} (cover : Feasible graph weight) :
    polynomialValue weight (form.polynomial graph) ≤ 0 := by
  obtain ⟨shape, matrix⟩ := Bool.and_eq_true_iff.mp accepted
  exact form.nonpositive_of_exact
    (fun row hr => beq_iff_eq.mp (List.all_eq_true.mp shape row hr))
    (beq_iff_eq.mp matrix) cover

def CompressedHost.rawConstraints (host : CompressedHost) : List SparsePolynomial :=
  (host.productBlocks.map fun p => negativeProducts (basicFacets host.graph) p) ++
    (host.forms.map fun form => form.polynomial host.graph)

def CompressedHost.checkCoefficients (host : CompressedHost) : Bool :=
  matchesRadix (rawHostPolynomial host.rawHost)
    (radixSum 9 (host.rawConstraints.map radixPolynomial))

theorem CompressedHost.checkCoefficients_value (host : CompressedHost)
    (accepted : host.checkCoefficients = true) (weight : Nat → Real) :
    polynomialValue weight (rawHostPolynomial host.rawHost) =
      (host.constraints.map (polynomialValue weight)).sum := by
  change matchesRadix _ _ = true at accepted
  rw [polynomialValue_eq_of_matchesRadix weight accepted, radixSum_value]
  simp [CompressedHost.rawConstraints, CompressedHost.constraints, List.map_map, Function.comp_def]

def CompressedHost.checkDirect (host : CompressedHost) : Bool :=
  host.forms.all SquareForm.checkDirect && host.checkCoefficients

theorem CompressedHost.rawValue_nonpositive_direct (host : CompressedHost)
    (accepted : host.checkDirect = true) (value : MomentFunction) (supports : SupportsFeasible value) :
    host.rawHost.rawValue value ≤ 0 := by
  obtain ⟨forms, coefficients⟩ := Bool.and_eq_true_iff.mp accepted
  rw [rawValue_eq_polynomial]
  apply supports host.graph
  intro weight feasible
  exact host.sound_of_value weight feasible
    (fun form hf => form.checkDirect_sound (List.all_eq_true.mp forms form hf) feasible)
    (host.checkCoefficients_value coefficients weight)

theorem compressedSum_nonpositive_direct (hosts : List CompressedHost)
    (accepted : hosts.all CompressedHost.checkDirect = true)
    (value : MomentFunction) (supports : SupportsFeasible value) :
    (hosts.map fun host => host.rawHost.rawValue value).sum ≤ 0 := by
  induction hosts with
  | nil => exact le_rfl
  | cons hd tl ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp accepted
    exact add_nonpos (hd.rawValue_nonpositive_direct head value supports) (ih tail)

end Jacobson.Certificate.Local

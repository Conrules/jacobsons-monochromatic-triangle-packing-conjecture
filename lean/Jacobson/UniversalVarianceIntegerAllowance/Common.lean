import Jacobson.CertificateRootRowTolerance
import Jacobson.CertificateRootedStateLiteral
import Jacobson.CertificateUniversalVarianceRootRows
import Jacobson.CertificateUniversalVariance

namespace Jacobson.Certificate.UniversalVariance.IntegerWitness
open Orbits
abbrev denominator : Int := 281474976710656
abbrev budget : Int := 22902416101654291042137192058208475524202598450958040875744945541217825779682753667884542260651857216218852519365836800
noncomputable def original : List RawHost := rootedRows
theorem allowance_bound : (budget : ℝ) ≤
    (denominator : ℝ)*(objectiveScale : ℝ)*(31/50000 : ℝ) := by
  norm_num [budget,denominator,objectiveScale]
end Jacobson.Certificate.UniversalVariance.IntegerWitness

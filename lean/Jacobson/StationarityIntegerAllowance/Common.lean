import Jacobson.CertificateRootRowTolerance
import Jacobson.CertificateRootedStateLiteral
import Jacobson.CertificateStationarityComponentRows
import Jacobson.CertificateStationarity

namespace Jacobson.Certificate.Stationarity.IntegerWitness
open Orbits
abbrev denominator : Int := 1152921504606846976
abbrev budget : Int := 343706013829094896351384918166897910982747414834521802895745593650094048622490828262743359694219936500843101833393807455967811937317966270599495396884480
noncomputable def original : List RawHost := SourceRows.rootedRows.toList
theorem allowance_bound : (budget : ℝ) ≤
    (denominator : ℝ)*(objectiveScale : ℝ)*(7/1000000 : ℝ) := by
  norm_num [budget,denominator,objectiveScale]
end Jacobson.Certificate.Stationarity.IntegerWitness

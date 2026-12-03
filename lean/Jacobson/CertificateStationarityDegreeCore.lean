import Jacobson.CertificatePackedKernel

/-! The four types of degree test at fixed positions of a six-vertex draw.
The table stores separate nonnegative coefficients of each marked weight
and its complement. -/

namespace Jacobson.Certificate.Stationarity.Degree

open RootNumerics

abbrev MarkedTest := Nat × List (Nat × Nat)

structure Tables where
  linear : Array (Array (MarkedTest × MarkedTest))
  quadratic : Array (Nat × Nat)

def rootFiveEdges : List Nat := [0, 1, 2, 3, 5, 6, 7, 9, 10, 12]
def rootFourEdges : List Nat := [0, 1, 2, 5, 6, 9]

def linearTests (data : Tables) (mask : Nat) : MarkedTest × MarkedTest :=
  let word := extract mask rootFiveEdges
  ((data.linear[word/64]?.getD #[])[word%64]?).getD ((0,[]),(0,[]))

def quadraticTests (data : Tables) (mask : Nat) : Nat × Nat :=
  data.quadratic[extract mask rootFourEdges]?.getD (0,0)

def testPolynomial (test : MarkedTest) : Polynomial :=
  let marked := rootFiveEdges.zip test.2
  ([], (test.1 : Int) + ((marked.map fun p => p.2.2).sum : Int)) ::
    marked.map (fun (e,z,gap) => ([e],(z : Int)-gap))

private def linearProduct (constant linear : Int) (test : MarkedTest) : Polynomial :=
  (testPolynomial test).flatMap fun (m,c) =>
    [(m,constant*c),(sortEdges (4::m),linear*c)]

private def quadraticProduct (test : Nat) (constant linear bilinear : Int) : Polynomial :=
  let scale : Int := 2 * test
  [([],scale*constant),([3],scale*linear),([4],scale*linear),([3,4],scale*bilinear)]

/-- The attachment edges are `05` for the linear rows and `04,05` for
the quadratic rows. The quadratic factor two equalizes the two pose
multiplicities. -/
def labelled (data : Tables) (mask : Nat) : Polynomial :=
  let tests := linearTests data mask
  let quad := quadraticTests data mask
  let signed := if mask.testBit 3 == mask.testBit 4 then 999928089600 else 1000071910400
  linearProduct 495787 (-2500000) tests.1 ++
    linearProduct (-201721) 1000000 tests.2 ++
    quadraticProduct quad.1 (495787*201721) (-500044750000) 2500000000000 ++
    quadraticProduct quad.2 39999954671 (-200000000000) signed

def atPose (data : Tables) (mask : Nat) (edges : Array Nat) : Polynomial :=
  relabel edges (labelled data (extract mask edges.toList))

open Lean

private def parseMarks : List Nat → Option (List (Nat × Nat))
  | [] => some []
  | z::gap::rest => ((z,gap)::·) <$> parseMarks rest
  | [_] => none

private def parseTest (text : String) : Option MarkedTest := do
  let plain::marks ← (text.splitOn ",").mapM String.toNat? | none
  return (plain, ← parseMarks marks)

private def parseTests (text : String) : Option (MarkedTest × MarkedTest) := do
  let [low,high] := text.splitOn "|" | none
  return ((← parseTest low),(← parseTest high))

elab "degreeLinearTable%" payload:str : term => do
  let some rows := (payload.getString.splitOn ";").mapM parseTests
    | throwErrorAt payload "invalid stationarity degree-test table"
  return toExpr rows.toArray

end Jacobson.Certificate.Stationarity.Degree

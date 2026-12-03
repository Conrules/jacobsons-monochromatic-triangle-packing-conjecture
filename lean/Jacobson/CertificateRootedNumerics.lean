
import Lean

/-! The numerical part of checking an oriented rooted polynomial.
A scheme stores positions and indices. The coefficient table is a
parameter, so numerical checks need not import the measure model. -/
namespace Jacobson.Certificate.RootNumerics

abbrev Polynomial := List (List Nat × Int)

structure Scheme where
  root : List Nat
  left : List Nat
  right : List Nat
  markLeft : List Nat
  markRight : List Nat
  indices : Array Nat
  deriving Repr, DecidableEq

structure Family where
  scheme : Scheme
  rootMask : Nat
  dim : Nat
  factor : Polynomial
  deriving Repr, DecidableEq

def extract (mask : Nat) (edges : List Nat) : Nat :=
  edges.zipIdx.foldl (fun acc (e,i) => acc+if mask.testBit e then 2^i else 0) 0

def Scheme.featuresAt (s : Scheme) (dim code : Nat) (right : Bool) : List (Nat × List Nat) :=
  let marked := [] :: ((if right then s.markRight else s.markLeft).map fun e => [e])
  marked.zipIdx.filterMap fun (m,k) =>
    let i := s.indices[code*(s.markLeft.length+1)+k]?.getD 0
    if i < dim then some (i,m) else none

def Scheme.features (s : Scheme) (dim mask : Nat) (right : Bool) : List (Nat × List Nat) :=
  s.featuresAt dim (extract mask (if right then s.right else s.left)) right

def insertEdge (e : Nat) : List Nat → List Nat
  | [] => [e]
  | f::L => if e ≤ f then e::f::L else f::insertEdge e L

def sortEdges (m : List Nat) : List Nat := m.foldr insertEdge []

/-- The coefficient order is column-major, with the right extension
supplying the column index. -/
abbrev Entry := Nat → Nat → Nat → Int

def Family.orientAt (s : Family) (entry : Nat → Nat → Int) (root left right : Nat) : Polynomial :=
  if root == s.rootMask then
    let leftFeatures := s.scheme.featuresAt s.dim left false
    let rightFeatures := s.scheme.featuresAt s.dim right true
    s.factor.flatMap fun (m,a) =>
      rightFeatures.flatMap fun (j,r) =>
        leftFeatures.map fun (i,l) =>
          (sortEdges (m ++ sortEdges (l ++ r)), (-1)*(a*entry i j))
  else []

def Family.oriented (s : Family) (entry : Nat → Nat → Int) (mask : Nat) : Polynomial :=
  s.orientAt entry (extract mask s.scheme.root) (extract mask s.scheme.left)
    (extract mask s.scheme.right)

def oriented (families : List Family) (entry : Entry) (mask : Nat) : Polynomial :=
  families.zipIdx.flatMap fun (family,g) => family.oriented (entry g) mask

def relabel (edges : Array Nat) (polynomial : Polynomial) : Polynomial :=
  polynomial.map fun (m,c) => (sortEdges (m.map fun e => edges[e]?.getD 0),c)

def key (m : List Nat) : Nat :=
  m.foldl (fun k e => 16*k+e+1) 0

def mergeAdjacent : Polynomial → Polynomial
  | [] => []
  | (m,c)::rest =>
    match mergeAdjacent rest with
    | [] => [(m,c)]
    | (n,d)::tail =>
      if m == n then (m,c+d)::tail else (m,c)::(n,d)::tail

abbrev KeyedTerm := Nat × (List Nat × Int)

def splitKey (bit : Nat) : List KeyedTerm → List KeyedTerm × List KeyedTerm
  | [] => ([],[])
  | x::xs =>
    let (low,high) := splitKey bit xs
    if x.1.testBit bit then (low,x::high) else (x::low,high)

def sortKeys : Nat → List KeyedTerm → List KeyedTerm
  | 0, xs => xs
  | bits+1, xs =>
    let (low,high) := splitKey bits xs
    sortKeys bits low ++ sortKeys bits high

def normalize (p : Polynomial) : Polynomial :=
  let tagged := p.map (fun t => (key t.1,t))
  (mergeAdjacent ((sortKeys 12 tagged).map Prod.snd)).filter fun term => term.2 != 0

def atPose (families : List Family) (entry : Entry) (mask : Nat) (e : Array Nat) : Polynomial :=
  relabel e (oriented families entry (extract mask e.toList))

def chunk (families : List Family) (entry : Entry) (mask : Nat)
    (edges : List (Array Nat)) : Polynomial :=
  normalize (edges.flatMap fun p => normalize (atPose families entry mask p))

end Jacobson.Certificate.RootNumerics

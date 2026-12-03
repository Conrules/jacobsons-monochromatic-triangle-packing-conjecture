import Jacobson.CertificateRootedStateTable

namespace Jacobson.Certificate.RootNumerics

/-- A direct comparison of raw terms avoids sorting or merging either list. -/
def checkStateWindowRaw (g : Group) (w : StateWindow) (entry : Entry) : Bool :=
  (List.range w.rows.size).all fun i => (List.range (2^g.layout.right.length)).all fun j =>
    w.atOffset i j == g.atCodes entry (w.first+i) j

end Jacobson.Certificate.RootNumerics

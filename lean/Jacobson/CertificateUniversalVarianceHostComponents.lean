import Jacobson.CertificateAssembly

/-! The six sources in one universal variance block. -/
namespace Jacobson.Certificate.UniversalVariance

open Orbits Local Assembly

structure HostComponents where
  total : RawHost
  objective : RawHost
  fee : RawHost
  projected : RawHost
  localTerm : RawHost
  rooted : RawHost
  globalTerm : RawHost

private def merge (a b : RawHost) : RawHost :=
  ⟨a.mask, a.degreeThree, List.zipWith (· + ·) a.coefficients b.coefficients⟩

private def zeroLike (h : RawHost) : RawHost :=
  ⟨h.mask, h.degreeThree, List.replicate h.coefficients.length 0⟩

private theorem zeroLike_value (h : RawHost) (value : MomentFunction) :
    (zeroLike h).rawValue value = 0 := by
  unfold RawHost.rawValue RawHost.terms
  rw [List.map_map]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨⟨m,c⟩,hc,rfl⟩ := List.mem_map.mp hx
  have hc' : c = 0 := by
    have he := (List.of_mem_zip hc).2
    change c ∈ List.replicate h.coefficients.length 0 at he
    simpa [List.mem_replicate] using (List.mem_replicate.mp he).2
  simp [Term.value,hc']

private def HostComponents.rootWithGlobal (c : HostComponents) : RawHost :=
  merge c.rooted c.globalTerm

private def HostComponents.other (c : HostComponents) : RawHost :=
  merge (merge c.projected c.localTerm) c.rootWithGlobal

private def HostComponents.outer (c : HostComponents) : Components :=
  ⟨c.total,c.objective,c.fee,c.other⟩

private def HostComponents.middle (c : HostComponents) : Components :=
  ⟨c.other,c.projected,c.localTerm,c.rootWithGlobal⟩

private def HostComponents.inner (c : HostComponents) : Components :=
  ⟨c.rootWithGlobal,c.rooted,c.globalTerm,zeroLike c.rooted⟩

def HostComponents.check (c : HostComponents) : Bool :=
  (c.outer.check && c.middle.check) && c.inner.check

theorem HostComponents.evaluate (c : HostComponents) (h : c.check = true)
    (value : MomentFunction) :
    c.total.rawValue value = c.objective.rawValue value + c.fee.rawValue value +
      c.projected.rawValue value + c.localTerm.rawValue value +
      c.rooted.rawValue value + c.globalTerm.rawValue value := by
  obtain ⟨pair,inner⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨outer,middle⟩ := Bool.and_eq_true_iff.mp pair
  have ho := c.outer.evaluate outer value
  have hm := c.middle.evaluate middle value
  have hi := c.inner.evaluate inner value
  change c.total.rawValue value = c.objective.rawValue value + c.fee.rawValue value +
    c.other.rawValue value at ho
  change c.other.rawValue value = c.projected.rawValue value + c.localTerm.rawValue value +
    c.rootWithGlobal.rawValue value at hm
  change c.rootWithGlobal.rawValue value = c.rooted.rawValue value + c.globalTerm.rawValue value +
    (zeroLike c.rooted).rawValue value at hi
  rw [ho,hm,hi,zeroLike_value]
  ring

theorem evaluate_host_components (blocks : List HostComponents)
    (h : blocks.all HostComponents.check = true) (value : MomentFunction) :
    (blocks.map fun c => c.total.rawValue value).sum =
      (blocks.map fun c => c.objective.rawValue value).sum +
      (blocks.map fun c => c.fee.rawValue value).sum +
      (blocks.map fun c => c.projected.rawValue value).sum +
      (blocks.map fun c => c.localTerm.rawValue value).sum +
      (blocks.map fun c => c.rooted.rawValue value).sum +
      (blocks.map fun c => c.globalTerm.rawValue value).sum := by
  induction blocks with
  | nil => simp
  | cons hd tl ih =>
    obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp h
    simp only [List.map_cons,List.sum_cons,hd.evaluate hh value,ih ht]
    ring

end Jacobson.Certificate.UniversalVariance

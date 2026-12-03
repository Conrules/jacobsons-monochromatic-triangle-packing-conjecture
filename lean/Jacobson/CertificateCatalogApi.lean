import Jacobson.CertificateUniversalLowerOrbits
import Jacobson.CertificateTransportSemantics

namespace Jacobson.Certificate.Orbits

private theorem rawPositionPerm (group : GroupMap) (accepted : group.check = true) :
    (group.positions.map Step.term).Perm group.raw := by
  have hc := Bool.and_eq_true_iff.mp accepted
  have horder := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc.1).1).2
  have ordered := congrArg (List.map Prod.fst) (beq_iff_eq.mp horder)
  rw [List.zipIdx_map_fst] at ordered
  simp only [GroupMap.ordered, List.map_map, Function.comp_def] at ordered
  rw [← ordered]
  exact (radixSortBy_perm Step.position _ _).symm.map Step.term

private theorem position_transport (group : GroupMap) (accepted : group.check = true)
    (step : Step) (inGroup : step ∈ group.positions) :
    ∃ t : Transport, t.check = true ∧ t.source = group.mask ∧ t.target = step.term.key.mask := by
  have all := Bool.and_eq_true_iff.mp accepted
  have raw := Bool.and_eq_true_iff.mp all.1
  have transports := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp raw.1).1).2
  obtain ⟨m, checked⟩ : ∃ m, group.cell m step = true := by
    rw [GroupMap.positions, List.mem_append] at inGroup
    rcases inGroup with direct | moment
    · exact ⟨[], List.all_eq_true.mp raw.2 _ direct⟩
    · obtain ⟨cell, hc, hs⟩ := List.mem_flatMap.mp moment
      exact ⟨cell.representative, List.all_eq_true.mp (List.all_eq_true.mp all.2 _ hc) _ hs⟩
  have conditions := Bool.and_eq_true_iff.mp checked
  have bounds := Bool.and_eq_true_iff.mp conditions.1
  have loc : step.transport < group.transports.size := of_decide_eq_true bounds.2
  let t := group.transports[step.transport]
  have facts := conditions.2
  simp only [Array.getElem?_eq_getElem loc, Option.getD_some] at facts
  have mapped := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp facts).1
  have present : t ∈ group.transports.toList := by
    refine List.mem_of_getElem? (i := step.transport) ?_
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem loc]
  exact ⟨t, List.all_eq_true.mp transports _ present, beq_iff_eq.mp mapped.1, beq_iff_eq.mp mapped.2⟩

set_option maxRecDepth 20000 in
/-- Every source host of an accepted group is reached by one of its
checked vertex and color transports. -/
theorem GroupMap.source_host_transport (group : GroupMap) (accepted : group.check = true)
    (host : RawHost) (belongs : host ∈ group.sources) :
    ∃ t : Transport, t.check = true ∧ t.source = group.mask ∧ t.target = host.mask := by
  have h := Bool.and_eq_true_iff.mp accepted
  have sources := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp h.1).1).1).1
  have hostCheck := List.all_eq_true.mp sources host belongs
  have shape : host.basis.length = host.coefficients.length := beq_iff_eq.mp hostCheck
  have nonemptyBasis : 0 < host.basis.length := by
    cases hd : host.degreeThree with
    | false =>
      change 0 < (if host.degreeThree then cubicMonomials else Projected.quadraticMonomials).length
      rw [hd]
      decide
    | true =>
      change 0 < (if host.degreeThree then cubicMonomials else Projected.quadraticMonomials).length
      rw [hd]
      decide
  have termLength : 0 < host.terms.length := by
    simpa only [RawHost.terms, List.length_map, List.length_zip, ← shape, min_self] using nonemptyBasis
  have termIn : host.terms[0]'termLength ∈ group.raw := by
    exact List.mem_flatMap.mpr ⟨host, belongs, List.getElem_mem termLength⟩
  have target : (host.terms[0]'termLength).key.mask = host.mask := by
    obtain ⟨term, ht, termEq⟩ := List.mem_map.mp (List.getElem_mem termLength)
    change (⟨⟨host.mask, term.1⟩, term.2⟩ : Term) = host.terms[0]'termLength at termEq
    rw [← termEq]
  obtain ⟨step, stepIn, hterm⟩ := List.mem_map.mp
    ((rawPositionPerm group accepted).mem_iff.mpr termIn)
  obtain ⟨t, ht, hsource, htarget⟩ := position_transport group accepted step stepIn
  exact ⟨t, ht, hsource, htarget.trans (congrArg (fun term : Term => term.key.mask) hterm |>.trans target)⟩

end Jacobson.Certificate.Orbits

namespace Jacobson.Certificate.UniversalLower

open Orbits Relabeling

/- The checked enumeration independent of coefficients. Each source block
is used once after the 78 orbit groups are flattened. -/
private def rawHostOrder : List Nat := [0, 155, 1, 154, 2, 153, 3, 152, 4, 148, 5, 147, 6, 149, 7, 150, 8, 151, 9, 139, 10, 142, 11, 138, 12, 140, 13, 143, 14, 144, 15, 141, 16, 145, 17, 146, 18, 126, 19, 124, 20, 127, 21, 129, 22, 130, 23, 134, 156, 163, 24, 123, 25, 125, 26, 128, 27, 131, 28, 132, 29, 133, 30, 135, 31, 136, 32, 137, 33, 108, 34, 103, 35, 109, 36, 105, 37, 111, 38, 112, 39, 102, 40, 104, 41, 110, 42, 106, 43, 107, 44, 113, 45, 114, 46, 116, 47, 115, 48, 117, 49, 120, 50, 119, 51, 118, 157, 162, 52, 121, 53, 122, 54, 82, 55, 80, 56, 83, 57, 91, 58, 78, 59, 81, 60, 84, 61, 85, 62, 92, 63, 93, 64, 79, 65, 86, 66, 87, 67, 88, 68, 89, 69, 94, 70, 96, 71, 95, 72, 97, 73, 90, 74, 98, 158, 160, 75, 99, 76, 100, 159, 161, 77, 101]

set_option maxRecDepth 32768 in
private theorem rawHostOrder_sorted : radixSort 8 rawHostOrder = List.range rawHosts.size := by
  decide

set_option maxRecDepth 32768 in
theorem sources_cover_rawHosts :
    (maps.flatMap GroupMap.sources).Perm rawHosts.toList := by
  apply sources_perm (permutation := rawHostOrder)
  · rw [← rawHostOrder_sorted]
    exact (radixSort_perm _ _).symm
  · rfl

theorem rawHost_to_group (host : RawHost) (occurs : host ∈ rawHosts.toList) :
    ∃ group ∈ maps, ∃ swap : Bool, ∃ permutation : SixPermutations,
      relabelHost permutation (optionallySwap swap (graphOfMask group.mask)) = graphOfMask host.mask := by
  obtain ⟨group, hg, hh⟩ := List.mem_flatMap.mp (sources_cover_rawHosts.mem_iff.mpr occurs)
  obtain ⟨transport, ht, hs, hd⟩ :=
    group.source_host_transport (List.all_eq_true.mp maps_checked group hg) host hh
  refine ⟨group, hg, transport.swapColors, checkedPermutation transport ht, ?_⟩
  simpa only [hs, hd] using transported_host transport ht

end Jacobson.Certificate.UniversalLower

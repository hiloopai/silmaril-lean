module

public import Silmaril.Semantics.FunctionBag.Atomic.Defs
import Mathlib.Data.List.Nodup

public section

namespace Silmaril.Semantics.FunctionBag.Proofs

variable {ABI Effect B R : Type} {s : Shape ABI Effect}

theorem slice_valid (valid : s.Valid) {members : List FunctionId}
    (unique : members.Nodup) : (s.slice members).Valid := by
  obtain ⟨_, imports, exports, _, importOK, exportOK⟩ := valid
  refine ⟨unique, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.Nodup.sublist (List.filter_sublist.map _) imports
  · exact List.Nodup.sublist (List.filter_sublist.map _) exports
  · intro w h
    simpa [Shape.slice, Bool.and_eq_true] using (List.mem_filter.mp h).2
  · intro i h
    obtain ⟨listed, selected⟩ := List.mem_filter.mp h
    exact ⟨by simpa [Shape.slice] using selected, (importOK i listed).2⟩
  · intro o h
    obtain ⟨listed, selected⟩ := List.mem_filter.mp h
    exact ⟨by simpa [Shape.slice] using selected, (exportOK o listed).2⟩

theorem singleton_decomposition {sig : Function.Signature}
    (bag : Bag s sig.Body R) (identify : FunctionId → sig.Internal)
    (f : {f // f ∈ s.members}) (name : sig.Internal) (row : sig.Body) :
    (bag.singleton f).decomposition identify name row ↔
      identify f.val = name ∧ bag.body f = row := by
  constructor
  · rintro ⟨⟨g, member⟩, hname, hbody⟩
    have same : g = f.val := List.mem_singleton.mp member
    subst g
    exact ⟨hname, hbody⟩
  · intro h
    exact ⟨⟨f.val, List.mem_singleton_self _⟩, h⟩

private theorem restorePorts {Port : Type} (name : Port → String)
    (original collected : List Port) (unique : (original.map name).Nodup)
    (coverage : ∀ p, p ∈ collected ↔ p ∈ original) :
    (original.map name).filterMap (fun key => collected.find? fun p => name p == key) = original := by
  rw [List.filterMap_map]
  conv_rhs => rw [← List.map_id original]
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro p hp
  have existsMatch : (collected.find? fun q => name q == name p).isSome :=
    List.find?_isSome.mpr ⟨p, (coverage p).mpr hp, by simp⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp existsMatch
  have sameName : name q = name p := by simpa using List.find?_some hq
  have sameRow := List.inj_on_of_nodup_map unique
    ((coverage q).mp (List.mem_of_find?_eq_some hq)) hp sameName
  simpa [sameRow] using hq

private theorem slicePortCoverage {Port : Type} (location : Port → FunctionId)
    (ports : List Port) (located : ∀ p ∈ ports, location p ∈ s.members) (p : Port) :
    p ∈ s.members.attach.flatMap (fun f => ports.filter fun q => [f.val].contains (location q)) ↔
      p ∈ ports := by
  simp only [List.mem_flatMap, List.mem_attach, true_and, List.mem_filter,
    List.contains_iff_mem, List.mem_singleton]
  exact ⟨fun ⟨_, hp, _⟩ => hp, fun hp => ⟨⟨location p, located p hp⟩, hp, rfl⟩⟩

theorem recompose_singletons (valid : s.Valid) :
    s.wiring.recompose (fun f => s.singleton f.val) = s := by
  have imports := restorePorts (fun i : Import ABI Effect => i.cut.name) s.imports _
    valid.2.1 (slicePortCoverage (·.cut.fromSite.1) s.imports fun i hi => (valid.2.2.2.2.1 i hi).1)
  have exports := restorePorts (fun o : Export ABI Effect => o.cut.name) s.exports _
    valid.2.2.1 (slicePortCoverage (·.cut.target) s.exports fun o ho => (valid.2.2.2.2.2 o ho).1)
  unfold Shape.wiring Shape.Wiring.recompose Shape.singleton Shape.slice
  dsimp only
  rw [imports, exports]

theorem recompose_bag_singletons (bag : Bag s B R) (valid : s.Valid) :
    cast (congrArg (fun cut => Bag cut B R) (recompose_singletons valid))
      (Bag.recompose s.wiring (fun f => s.singleton f.val) bag.singleton
        (fun f => List.mem_singleton_self f.val) bag.residual) = bag := by
  have cast_fixed {a b : Shape ABI Effect} (h : a = b) (left : Bag a B R) (right : Bag b B R)
      (bodies : ∀ f, left.body f = right.body ⟨f.val, h ▸ f.property⟩)
      (residuals : left.residual = right.residual) :
      cast (congrArg (fun cut => Bag cut B R) h) left = right := by
    subst b
    cases left
    cases right
    cases funext bodies
    cases residuals
    rfl
  exact cast_fixed (recompose_singletons valid) _ _ (fun _ => rfl) rfl

end Silmaril.Semantics.FunctionBag.Proofs

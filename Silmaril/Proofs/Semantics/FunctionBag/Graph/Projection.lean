module

public import Silmaril.Semantics.FunctionBag.Graph.Defs
import Silmaril.Semantics.Region.Tree.CFG.Thms

public section
namespace Silmaril.Semantics.FunctionBag.Proofs

open Silmaril.Semantics.Region.Tree (FlatCFG LabelCover SegCFG TreeRow flatten_lift)

universe u v w

variable {ABI Effect Kind : Type} {s : Shape ABI Effect}

theorem callKeys_iff (s : Shape ABI Effect) (key : SiteKey) :
    key ∈ s.callKeys ↔ (∃ w ∈ s.wires, w.key = key) ∨
      (∃ i ∈ s.imports, i.cut.fromSite = key) := by
  simp only [Shape.callKeys, List.mem_dedup, List.mem_append, List.mem_map]

private theorem callSite_admits_iff (s : Shape ABI Effect) (kind : SiteKey → Kind)
    (key : SiteKey) (target : FunctionId) :
    (s.callSite kind key).Admits target ↔ s.CallAdmitted key target := by
  rcases key with ⟨f, site⟩
  simp only [Shape.callSite, CallComponent.CallSite.Admits, Shape.CallAdmitted, List.mem_append,
    List.mem_map, List.mem_filterMap, List.mem_filter, decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro ((⟨⟨caller, addr, callee⟩, ⟨listed, eq⟩, rfl⟩ | ⟨i, ⟨listed, eq⟩, bound⟩) |
        ⟨i, listed, eq, bound⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact Or.inl listed
    · exact Or.inr ⟨i, listed, eq, Or.inl bound⟩
    · exact Or.inr ⟨i, listed, eq, Or.inr bound⟩
  · rintro (listed | ⟨i, listed, eq, bound | bound⟩)
    · exact Or.inl (Or.inl ⟨⟨f, site, target⟩, ⟨listed, rfl⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, ⟨listed, eq⟩, bound⟩)
    · exact Or.inr ⟨i, listed, eq, bound⟩

theorem callGraph_valid (valid : s.Valid) (kind : SiteKey → Kind) : (s.callGraph kind).Valid := by
  have keys : ((s.callGraph kind).sites.map (·.origin.key)) = s.callKeys := by
    simp [Shape.callGraph, List.map_map, Function.comp_def, Shape.callSite]
  refine ⟨valid.1, keys ▸ List.nodup_dedup _, ?_⟩
  intro row listed
  obtain ⟨key, hk, rfl⟩ := List.mem_map.mp listed
  change key.1 ∈ s.members
  rcases (callKeys_iff s key).mp hk with ⟨w, hw, eq⟩ | ⟨i, hi, eq⟩
  · exact congrArg Prod.fst eq ▸ (valid.2.2.2.1 w hw).1
  · exact congrArg Prod.fst eq ▸ (valid.2.2.2.2.1 i hi).1

theorem callGraph_admits_iff (s : Shape ABI Effect) (kind : SiteKey → Kind)
    (e : CallComponent.Event FunctionId Nat Kind) :
    (s.callGraph kind).Admits e ↔
      e.origin.kind = kind e.origin.key ∧ s.CallAdmitted e.origin.key e.target := by
  rcases e with ⟨⟨f, site, k⟩, target⟩
  constructor
  · rintro ⟨row, listed, origin, admits⟩
    obtain ⟨⟨caller, addr⟩, _, rfl⟩ := List.mem_map.mp listed
    obtain ⟨rfl, rfl, rfl⟩ := CallComponent.Origin.mk.inj origin
    exact ⟨rfl, (callSite_admits_iff s kind _ _).mp admits⟩
  · rintro ⟨kindEq, admits⟩
    have listed : (f, site) ∈ s.callKeys := by
      apply (callKeys_iff s _).mpr
      rcases admits with hw | ⟨i, hi, eq, _⟩
      · exact Or.inl ⟨⟨f, site, target⟩, hw, rfl⟩
      · exact Or.inr ⟨i, hi, eq⟩
    refine ⟨_, List.mem_map_of_mem listed, ?_, (callSite_admits_iff s kind _ _).mpr admits⟩
    change (⟨f, site, kind (f, site)⟩ : CallComponent.Origin FunctionId Nat Kind) = ⟨f, site, k⟩
    rw [← show k = kind (f, site) from kindEq]

theorem callImport_site (kind : SiteKey → Kind) {port : CallComponent.Import FunctionId Nat}
    (h : s.CallImport port) :
    let row := s.callSite kind port.fromSite
    row ∈ (s.callGraph kind).sites ∧
      match port.target with
      | some target => target ∈ row.targets
      | none => row.openTargets = true := by
  obtain ⟨i, listed, rfl⟩ := h
  refine ⟨List.mem_map_of_mem ((callKeys_iff s _).mpr (.inr ⟨i, listed, rfl⟩)), ?_⟩
  cases bound : i.cut.target with
  | none =>
    exact List.any_eq_true.mpr ⟨i, listed, decide_eq_true ⟨rfl, bound⟩⟩
  | some target =>
    exact List.mem_append_right _ (List.mem_filterMap.mpr
      ⟨i, List.mem_filter.mpr ⟨listed, decide_eq_true rfl⟩, bound⟩)

theorem owner_entrance_iff (owner : Nat) (entry : CallComponent.Entry FunctionId Nat) :
    entry ∈ (s.ownerComponent owner).entries ↔ s.CallEntrance entry ∧ entry.target.owner = owner := by
  simp only [Shape.ownerComponent, Shape.CallEntrance, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨o, ⟨listed, owned⟩, eq⟩ => ⟨⟨o, listed, eq⟩, eq ▸ owned⟩,
    fun ⟨⟨o, listed, eq⟩, owned⟩ => ⟨o, ⟨listed, eq.symm ▸ owned⟩, eq⟩⟩

theorem owner_import_iff (owner : Nat) (port : CallComponent.Import FunctionId Nat) :
    port ∈ (s.ownerComponent owner).imports ↔ s.CallImport port ∧ port.fromSite.1.owner = owner := by
  simp only [Shape.ownerComponent, Shape.CallImport, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨i, ⟨listed, owned⟩, eq⟩ => ⟨⟨i, listed, eq⟩, eq ▸ owned⟩,
    fun ⟨⟨i, listed, eq⟩, owned⟩ => ⟨i, ⟨listed, eq.symm ▸ owned⟩, eq⟩⟩

theorem namedCFGEntry_iff (name : String) (target : FunctionId) :
    s.NamedCFGEntry name (.inl target) ↔ ∃ src, s.CallEntrance ⟨name, target, src⟩ := by
  constructor
  · rintro ⟨o, listed, nameEq, targetEq⟩
    exact ⟨o.cut.fromSite, o, listed, by rw [← nameEq, Sum.inl.inj targetEq]⟩
  · rintro ⟨src, o, listed, cutEq⟩
    exact ⟨o, listed, congrArg (·.name) cutEq, congrArg Sum.inl (congrArg (·.target) cutEq).symm⟩

theorem owner_hasImport_iff (s : Shape ABI Effect) (owner : Nat) (key : SiteKey)
    (target : Option FunctionId) :
    (s.ownerComponent owner).HasImport key target ↔
      key.1.owner = owner ∧ ∃ i ∈ s.imports, i.cut.fromSite = key ∧ i.cut.target = target := by
  simp only [Shape.ownerComponent, CallComponent.Component.HasImport, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨i, ⟨listed, owned⟩, rfl⟩, rfl, rfl⟩
    exact ⟨owned, i, listed, rfl, rfl⟩
  · rintro ⟨owned, i, listed, rfl, rfl⟩
    exact ⟨i.cut, ⟨i, ⟨listed, owned⟩, rfl⟩, rfl, rfl⟩

theorem owner_hasEntry_iff (s : Shape ABI Effect) (owner : Nat) (key : Option SiteKey)
    (target : FunctionId) :
    (s.ownerComponent owner).HasEntry key target ↔
      target.owner = owner ∧ ∃ o ∈ s.exports, o.cut.fromSite = key ∧ o.cut.target = target := by
  simp only [Shape.ownerComponent, CallComponent.Component.HasEntry, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨o, ⟨listed, owned⟩, rfl⟩, rfl, rfl⟩
    exact ⟨owned, o, listed, rfl, rfl⟩
  · rintro ⟨owned, o, listed, rfl, rfl⟩
    exact ⟨o.cut, ⟨o, ⟨listed, owned⟩, rfl⟩, rfl, rfl⟩

theorem dispatchCFG_edge_closed (valid : s.Valid) (entry : {f // f ∈ s.members}) {a b}
    (edge : b ∈ (s.dispatchCFG entry).successors a) :
    a ∈ (s.dispatchCFG entry).internal ∧
      b ∈ (s.dispatchCFG entry).internal ∪ (s.dispatchCFG entry).exits := by
  cases a with
  | inr _ => exact (False.elim edge)
  | inl f =>
    cases b with
    | inl g =>
      obtain ⟨site, listed⟩ := edge
      obtain ⟨src, dst⟩ := valid.2.2.2.1 ⟨f, site, g⟩ listed
      exact ⟨⟨_, src, rfl⟩, Or.inl ⟨_, dst, rfl⟩⟩
    | inr i =>
      obtain ⟨listed, rfl⟩ := edge
      exact ⟨⟨_, (valid.2.2.2.2.1 i listed).1, rfl⟩, Or.inr ⟨_, listed, rfl⟩⟩

theorem localSiteCover_tree_iff {V : Type u} {Seg : Type v} {Lab : Type w}
    {cfg : {f // f ∈ s.members} → FlatCFG Lab} {label : {f // f ∈ s.members} → Nat → Lab}
    (tree : {f // f ∈ s.members} → TreeRow V Seg Lab)
    (cover : ∀ f, LabelCover (tree f) (cfg f)) :
    s.LocalSiteCover (fun f => (SegCFG.lift (tree f) (cfg f)).flatten) label ↔
      s.LocalSiteCover cfg label := by
  have same : (fun f => (SegCFG.lift (tree f) (cfg f)).flatten) = cfg :=
    funext fun f => flatten_lift _ _ (cover f)
  rw [same]

end Silmaril.Semantics.FunctionBag.Proofs

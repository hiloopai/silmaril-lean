module

public import Silmaril.Semantics.FunctionBag.Graph.Defs
public import Silmaril.Semantics.CallComponent.Thms
public import Silmaril.Semantics.Region.Tree.CFG.Thms
import Silmaril.Proofs.Semantics.FunctionBag.Graph.Projection
import Silmaril.Proofs.Semantics.FunctionBag.Graph.Boundary

@[expose] public section
namespace Silmaril.Semantics.FunctionBag

open Silmaril.Semantics.Region.Tree (FlatCFG LabelCover SegCFG TreeRow flatten_lift)

universe u v w

variable {ABI Effect Kind Place : Type} {s : Shape ABI Effect} {policy : LinkPolicy ABI Effect Place}

theorem Shape.callKeys_iff (s : Shape ABI Effect) (key : SiteKey) :
    key ∈ s.callKeys ↔ (∃ w ∈ s.wires, w.key = key) ∨
      (∃ i ∈ s.imports, i.cut.fromSite = key) := Proofs.callKeys_iff s key

theorem Shape.callGraph_valid (valid : s.Valid) (kind : SiteKey → Kind) : (s.callGraph kind).Valid :=
  Proofs.callGraph_valid valid kind

/-- Coverage is exact for the declared rows and target policies, at the
client-supplied kind. It quantifies over no body steps. -/
theorem Shape.callGraph_admits_iff (s : Shape ABI Effect) (kind : SiteKey → Kind)
    (e : CallComponent.Event FunctionId Nat Kind) :
    (s.callGraph kind).Admits e ↔
      e.origin.kind = kind e.origin.key ∧ s.CallAdmitted e.origin.key e.target :=
  Proofs.callGraph_admits_iff s kind e

theorem Shape.owner_partition (s : Shape ABI Effect) (kind : SiteKey → Kind) :
    CallComponent.Partition (s.callGraph kind) s.ownerComponent FunctionId.owner := by
  intro f owner
  simp [Shape.ownerComponent, Shape.callGraph]

theorem Shape.owner_entrance_iff (s : Shape ABI Effect) (owner : Nat)
    (entry : CallComponent.Entry FunctionId Nat) :
    entry ∈ (s.ownerComponent owner).entries ↔ s.CallEntrance entry ∧ entry.target.owner = owner :=
  Proofs.owner_entrance_iff owner entry

theorem Shape.owner_import_iff (s : Shape ABI Effect) (owner : Nat)
    (port : CallComponent.Import FunctionId Nat) :
    port ∈ (s.ownerComponent owner).imports ↔ s.CallImport port ∧ port.fromSite.1.owner = owner :=
  Proofs.owner_import_iff owner port

/-- Exact import targets occur in the site's listed targets. An unresolved
import opens the site even if the row also has listed targets. -/
theorem Shape.callImport_site (s : Shape ABI Effect) (kind : SiteKey → Kind)
    {port : CallComponent.Import FunctionId Nat} (h : s.CallImport port) :
    let row := s.callSite kind port.fromSite
    row ∈ (s.callGraph kind).sites ∧
      match port.target with
      | some target => target ∈ row.targets
      | none => row.openTargets = true := Proofs.callImport_site kind h

/-- The owner cut retains witnesses for the original typed ports. This also
recovers typed witnesses when the existing cut checker guarantees coverage. -/
theorem Shape.owner_hasImport_iff (s : Shape ABI Effect) (owner : Nat) (key : SiteKey)
    (target : Option FunctionId) :
    (s.ownerComponent owner).HasImport key target ↔
      key.1.owner = owner ∧ ∃ i ∈ s.imports, i.cut.fromSite = key ∧ i.cut.target = target :=
  Proofs.owner_hasImport_iff s owner key target

theorem Shape.owner_hasEntry_iff (s : Shape ABI Effect) (owner : Nat) (key : Option SiteKey)
    (target : FunctionId) :
    (s.ownerComponent owner).HasEntry key target ↔
      target.owner = owner ∧ ∃ o ∈ s.exports, o.cut.fromSite = key ∧ o.cut.target = target :=
  Proofs.owner_hasEntry_iff s owner key target

theorem Shape.namedCFGEntry_iff (s : Shape ABI Effect) (name : String) (target : FunctionId) :
    s.NamedCFGEntry name (.inl target) ↔ ∃ src, s.CallEntrance ⟨name, target, src⟩ :=
  Proofs.namedCFGEntry_iff name target

/-- A declared entry name gives an internal root under shape validity. -/
theorem Shape.namedCFGEntry_root (valid : s.Valid) {name label} (h : s.NamedCFGEntry name label) :
    ∃ entry : {f // f ∈ s.members},
      (s.dispatchCFG entry).entry = label ∧ label ∈ (s.dispatchCFG entry).internal := by
  obtain ⟨o, listed, _, rfl⟩ := h
  have member := (valid.2.2.2.2.2 o listed).1
  exact ⟨⟨o.cut.target, member⟩, rfl, ⟨o.cut.target, member, rfl⟩⟩

theorem Shape.dispatchCFG_exits_iff (s : Shape ABI Effect) (entry : {f // f ∈ s.members}) (label) :
    label ∈ (s.dispatchCFG entry).exits ↔ ∃ name, s.NamedCFGExit name label :=
  ⟨fun ⟨i, listed, eq⟩ => ⟨i.cut.name, i, listed, rfl, eq⟩,
   fun ⟨_, i, listed, _, eq⟩ => ⟨i, listed, eq⟩⟩

theorem Shape.namedCFGExit_edge (s : Shape ABI Effect) (entry : {f // f ∈ s.members}) {name label}
    (h : s.NamedCFGExit name label) :
    ∃ i, i.cut.name = name ∧ label = .inr i ∧ s.CallImport i.cut ∧
      label ∈ (s.dispatchCFG entry).successors (.inl i.cut.fromSite.1) :=
  let ⟨i, listed, nameEq, eq⟩ := h
  ⟨i, nameEq, eq, ⟨i, listed, rfl⟩, eq ▸ ⟨listed, rfl⟩⟩

theorem Shape.dispatchCFG_edge_closed (valid : s.Valid) (entry : {f // f ∈ s.members}) {a b}
    (edge : b ∈ (s.dispatchCFG entry).successors a) :
    a ∈ (s.dispatchCFG entry).internal ∧
      b ∈ (s.dispatchCFG entry).internal ∪ (s.dispatchCFG entry).exits :=
  Proofs.dispatchCFG_edge_closed valid entry edge

theorem Shape.dispatchCFG_source_closed (valid : s.Valid) (entry : {f // f ∈ s.members}) :
    (s.dispatchCFG entry).SourceClosed := fun _ _ edge => (s.dispatchCFG_edge_closed valid entry edge).1

theorem Shape.dispatchCFG_internal_iff (s : Shape ABI Effect) (entry : {f // f ∈ s.members})
    (caller target : FunctionId) :
    Sum.inl target ∈ (s.dispatchCFG entry).successors (.inl caller) ↔
      ∃ site, s.Allows caller (.internal site target) := Iff.rfl

theorem Shape.dispatchCFG_open_iff (s : Shape ABI Effect) (entry : {f // f ∈ s.members})
    (caller : FunctionId) (name : String) :
    s.Allows caller (.openPort name) ↔
      ∃ i, Sum.inr i ∈ (s.dispatchCFG entry).successors (.inl caller) ∧ i.cut.name = name :=
  ⟨fun ⟨i, listed, eq, src⟩ => ⟨i, ⟨listed, src⟩, eq⟩,
   fun ⟨i, ⟨listed, src⟩, eq⟩ => ⟨i, listed, eq, src⟩⟩

/-- An independently proposed tree with the existing label cover lifts the
exact dispatch CFG, including its typed exits. -/
theorem Shape.dispatchCFG_tree {V : Type u} {Seg : Type v} (entry : {f // f ∈ s.members})
    (tree : TreeRow V Seg (FunctionId ⊕ Import ABI Effect))
    (cover : LabelCover tree (s.dispatchCFG entry)) :
    (SegCFG.lift tree (s.dispatchCFG entry)).flatten = s.dispatchCFG entry :=
  flatten_lift _ _ cover

theorem Shape.localSiteCover_tree_iff {V : Type u} {Seg : Type v} {Lab : Type w}
    {cfg : {f // f ∈ s.members} → FlatCFG Lab} {label : {f // f ∈ s.members} → Nat → Lab}
    (tree : {f // f ∈ s.members} → TreeRow V Seg Lab)
    (cover : ∀ f, LabelCover (tree f) (cfg f)) :
    s.LocalSiteCover (fun f => (SegCFG.lift (tree f) (cfg f)).flatten) label ↔
      s.LocalSiteCover cfg label := Proofs.localSiteCover_tree_iff tree cover

/-- A checked binding relates the two declared graph ports to its installed
wire. This is a boundary fact about the linked shape. -/
theorem LinkWitness.binding_boundary [DecidableEq ABI] [DecidableEq Effect]
    (w : LinkWitness s policy) {b : Binding ABI Effect} (listed : b ∈ w.bindings) :
    s.CallImport b.required.cut ∧ s.CallEntrance b.offered.cut ∧ b.wire ∈ w.flatten.wires :=
  let compatible := w.checked.2 b listed
  ⟨⟨b.required, compatible.1, rfl⟩, ⟨b.offered, compatible.2.1, rfl⟩,
    List.mem_append_right _ (List.mem_map_of_mem listed)⟩

theorem LinkWitness.flatten_callImport_iff [DecidableEq ABI] [DecidableEq Effect]
    (w : LinkWitness s policy) (port : CallComponent.Import FunctionId Nat) :
    w.flatten.CallImport port ↔ s.CallImport port ∧ w.resolve port.name = none :=
  Proofs.flatten_callImport_iff w port

/-- Exact linking changes dispatch but preserves the call admission bound at
all sites. The original import names must be unique, as in `Shape.Valid`. -/
theorem LinkWitness.flatten_callAdmitted_iff [DecidableEq ABI] [DecidableEq Effect]
    (w : LinkWitness s policy) (valid : s.Valid) (key : SiteKey) (target : FunctionId) :
    w.flatten.CallAdmitted key target ↔ s.CallAdmitted key target :=
  Proofs.flatten_callAdmitted_iff w valid key target

theorem LinkWitness.flatten_callGraph_admits_iff [DecidableEq ABI] [DecidableEq Effect]
    (w : LinkWitness s policy) (valid : s.Valid) (kind : SiteKey → Kind)
    (e : CallComponent.Event FunctionId Nat Kind) :
    (w.flatten.callGraph kind).Admits e ↔ (s.callGraph kind).Admits e := by
  rw [Shape.callGraph_admits_iff, Shape.callGraph_admits_iff, w.flatten_callAdmitted_iff valid]

/-- Restriction discards calls from removed callers. Retained callers have
the same call bounds, including formerly wired targets cut to new ports. -/
theorem RestrictionPorts.Valid.restrict_callAdmitted_iff {cut : RestrictionPorts ABI Effect}
    {keep : FunctionId → Bool} (checked : cut.Valid s keep) (key : SiteKey) (target : FunctionId) :
    (s.restrict keep cut).CallAdmitted key target ↔
      keep key.1 = true ∧ s.CallAdmitted key target :=
  Proofs.restrict_callAdmitted_iff checked key target

theorem RestrictionPorts.Valid.restrict_callGraph_admits_iff {cut : RestrictionPorts ABI Effect}
    {keep : FunctionId → Bool} (checked : cut.Valid s keep) (kind : SiteKey → Kind)
    (e : CallComponent.Event FunctionId Nat Kind) :
    ((s.restrict keep cut).callGraph kind).Admits e ↔
      keep e.origin.caller = true ∧ (s.callGraph kind).Admits e := by
  rw [Shape.callGraph_admits_iff, Shape.callGraph_admits_iff, checked.restrict_callAdmitted_iff]
  exact ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨b, a, c⟩ => ⟨a, b, c⟩⟩

end Silmaril.Semantics.FunctionBag

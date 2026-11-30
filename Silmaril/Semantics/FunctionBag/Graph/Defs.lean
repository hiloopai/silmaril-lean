module

public import Mathlib.Data.List.Dedup
public import Silmaril.Semantics.FunctionBag.Defs
public import Silmaril.Semantics.Region.Tree.CFG.Defs

/-! Structural graphs of finite function inventories. Call admission records
source-site target bounds. Dispatch distinguishes installed wires from typed
boundary ports. Executable coverage belongs to the body and extraction models. -/

@[expose] public section
namespace Silmaril.Semantics.FunctionBag

open Silmaril.Semantics.Region.Tree (FlatCFG)

universe u

abbrev SiteKey := FunctionId × Nat

abbrev Wire.key (w : Wire) : SiteKey := (w.caller, w.site)

variable {ABI Effect Kind : Type}

def Shape.callKeys (s : Shape ABI Effect) : List SiteKey :=
  (s.wires.map Wire.key ++ s.imports.map (·.cut.fromSite)).dedup

/-- Collect alternatives at one key. `callKeys` selects the keys in the graph. -/
def Shape.callSite (s : Shape ABI Effect) (kind : SiteKey → Kind) (key : SiteKey) :
    CallComponent.CallSite FunctionId Nat Kind :=
  ⟨⟨key.1, key.2, kind key⟩,
    (s.wires.filter (fun w => decide (w.key = key))).map (·.target) ++
      (s.imports.filter (fun i => decide (i.cut.fromSite = key))).filterMap (·.cut.target),
    s.imports.any (fun i => decide (i.cut.fromSite = key ∧ i.cut.target = none))⟩

/-- Group call alternatives at their exact caller-local site. The kind is
supplied by the client because the bag carries no classification of transfers. -/
def Shape.callGraph (s : Shape ABI Effect) (kind : SiteKey → Kind) :
    CallComponent.Graph FunctionId Nat Kind :=
  ⟨s.members, s.callKeys.map (s.callSite kind)⟩

/-- An installed wire, or a typed import whose exact or open bound admits the
callee. Export declarations describe ingress and do not generate call sites. -/
def Shape.CallAdmitted (s : Shape ABI Effect) (key : SiteKey) (target : FunctionId) : Prop :=
  ⟨key.1, key.2, target⟩ ∈ s.wires ∨
    ∃ i ∈ s.imports, i.cut.fromSite = key ∧ (i.cut.target = some target ∨ i.cut.target = none)

instance (s : Shape ABI Effect) (key : SiteKey) (target : FunctionId) :
    Decidable (s.CallAdmitted key target) := by
  unfold Shape.CallAdmitted
  infer_instance

/-- A named graph entrance and its typed export witness. `none` in `fromSite`
denotes ambient entry; `some` retains the caller and its local site. -/
def Shape.CallEntrance (s : Shape ABI Effect) (entry : CallComponent.Entry FunctionId Nat) : Prop :=
  ∃ o ∈ s.exports, o.cut = entry

/-- A named graph import and its typed witness. The cut retains the source
site and the optional exact target. -/
def Shape.CallImport (s : Shape ABI Effect) (port : CallComponent.Import FunctionId Nat) : Prop :=
  ∃ i ∈ s.imports, i.cut = port

/-- Forget port contracts for the call component checker. An owner assignment
is automatic. A complete cut remains subject to `CallComponent.Component.Valid`. -/
def Shape.ownerComponent (s : Shape ABI Effect) (owner : Nat) :
    CallComponent.Component FunctionId Nat where
  members := s.members.filter (fun f => decide (f.owner = owner))
  entries := (s.exports.filter (fun o => decide (o.cut.target.owner = owner))).map (·.cut)
  imports := (s.imports.filter (fun i => decide (i.cut.fromSite.1.owner = owner))).map (·.cut)

/-- A rooted view of installed wires and outgoing typed ports. Each internal
edge forgets its site, which remains available in `wires` and `callGraph`.
The caller chooses an inventoried entry for this view. -/
def Shape.dispatchCFG (s : Shape ABI Effect) (entry : {f // f ∈ s.members}) :
    FlatCFG (FunctionId ⊕ Import ABI Effect) where
  entry := .inl entry.val
  internal := {n | ∃ f ∈ s.members, n = .inl f}
  exits := {n | ∃ i ∈ s.imports, n = .inr i}
  successors
    | .inl f => {n | match n with
        | .inl g => ∃ site, s.Allows f (.internal site g)
        | .inr i => i ∈ s.imports ∧ i.cut.fromSite.1 = f}
    | .inr _ => ∅

/-- Each named export selects its target's dispatch label. Alias names may
select the same label. An individual dispatch CFG still has one chosen root. -/
def Shape.NamedCFGEntry (s : Shape ABI Effect) (name : String)
    (label : FunctionId ⊕ Import ABI Effect) : Prop :=
  ∃ o ∈ s.exports, o.cut.name = name ∧ label = .inl o.cut.target

/-- A named exit retains the entire typed import as its dispatch label. -/
def Shape.NamedCFGExit (s : Shape ABI Effect) (name : String)
    (label : FunctionId ⊕ Import ABI Effect) : Prop :=
  ∃ i ∈ s.imports, i.cut.name = name ∧ label = .inr i

/-- A coordinate map attaches each declared site to an internal or exit label
of the caller's local CFG. For byte CFGs this can be an explicit map from a
function-relative site to an instruction start or an outward call cut. -/
def Shape.LocalSiteCover {Lab : Type u} (s : Shape ABI Effect)
    (cfg : {f // f ∈ s.members} → FlatCFG Lab)
    (label : {f // f ∈ s.members} → Nat → Lab) : Prop :=
  ∀ f site, (f.val, site) ∈ s.callKeys →
    label f site ∈ (cfg f).internal ∪ (cfg f).exits

/-- Typed ports supplied for formerly wired edges crossing the selection.
Existing ports survive at their retained caller (import) or target (export). -/
structure RestrictionPorts (ABI Effect : Type) where
  imports : List (Import ABI Effect)
  exports : List (Export ABI Effect)

def Shape.restrict (s : Shape ABI Effect) (keep : FunctionId → Bool)
    (cut : RestrictionPorts ABI Effect) : Shape ABI Effect where
  members := s.members.filter keep
  wires := s.wires.filter (fun w => keep w.caller && keep w.target)
  imports := s.imports.filter (fun i => keep i.cut.fromSite.1) ++ cut.imports
  exports := s.exports.filter (fun o => keep o.cut.target) ++ cut.exports
  effects := s.effects

/-- Boundary obligations for restricting installed dispatch. The supplied
ports account for exactly the severed wires in each direction. Validity checks
retained names, endpoints and effects. The contracts of new ports are client
inputs, and coverage of possible incoming calls through open sites uses the
separate call-component checker. -/
structure RestrictionPorts.Valid (cut : RestrictionPorts ABI Effect) (s : Shape ABI Effect)
    (keep : FunctionId → Bool) : Prop where
  shape : (s.restrict keep cut).Valid
  imports_exact : ∀ (key : SiteKey) (target : Option FunctionId),
    (∃ i ∈ cut.imports, i.cut.fromSite = key ∧ i.cut.target = target) ↔
      ∃ f, target = some f ∧ ⟨key.1, key.2, f⟩ ∈ s.wires ∧
        keep key.1 = true ∧ keep f = false
  exports_exact : ∀ (key : Option SiteKey) (target : FunctionId),
    (∃ o ∈ cut.exports, o.cut.fromSite = key ∧ o.cut.target = target) ↔
      ∃ src : SiteKey, key = some src ∧ ⟨src.1, src.2, target⟩ ∈ s.wires ∧
        keep src.1 = false ∧ keep target = true

end Silmaril.Semantics.FunctionBag

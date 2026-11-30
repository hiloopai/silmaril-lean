module

public import Silmaril.Semantics.FunctionBag.Defs
public import Silmaril.Semantics.Footprint.Defs

/-! A symbol footprint observes a bag's declared cut and optional canonical
definition keys. The compatibility checks use one namespace for definition and
export spellings and at most one closed target per caller and site. -/

@[expose] public section
namespace Silmaril.Semantics.FunctionBag

structure DefinitionKey where
  symbol : String
  member : FunctionId
  deriving DecidableEq

/-- Members record scoped ownership, exports record offered ports (including
aliases), and imports record declared symbol demands. Wires record closed
demands by function ID. The effect account is the declared bound. -/
structure Footprint (ABI Effect : Type) where
  shape : Shape ABI Effect
  definitions : List DefinitionKey

variable {ABI Effect Place : Type} {s : Shape ABI Effect}

/-- The adapter may name a definition from its member and body. A missing key
leaves the member in the footprint. The cut supplies all the import and wire
rows seen here. Symbol references inside bodies, data accesses, and residual
payloads require separate extraction and coverage evidence. -/
def Bag.footprint {Body Residual : Type} (bag : Bag s Body Residual)
    (definitionKey : FunctionId → Body → Option String) : Footprint ABI Effect where
  shape := s
  definitions := s.members.attach.filterMap fun f =>
    (definitionKey f.val (bag.body f)).map fun symbol => ⟨symbol, f.val⟩

namespace Footprint

variable {left right upper : Footprint ABI Effect}

/-- The generic rows retain the full FunctionBag port types and effect bound. -/
abbrev Rows (ABI Effect : Type) :=
  Silmaril.Semantics.Footprint.Rows FunctionId DefinitionKey (Import ABI Effect)
    (Export ABI Effect) Wire Effect

def rows (view : Footprint ABI Effect) : Rows ABI Effect :=
  ⟨view.shape.members, view.definitions, view.shape.imports, view.shape.exports,
    view.shape.wires, view.shape.effects⟩

def ofRows (view : Rows ABI Effect) : Footprint ABI Effect :=
  ⟨⟨view.members, view.wires, view.requirements, view.exports, view.resources⟩, view.definitions⟩

def keys (view : Footprint ABI Effect) : Silmaril.Semantics.Footprint.Keys String :=
  view.rows.keys (·.symbol) (·.symbol) (·.symbol)

/-- All observed spellings, including aliases and unresolved import demands. -/
def symbols (view : Footprint ABI Effect) : List String :=
  view.definitions.map (·.symbol) ++ view.shape.exports.map (·.symbol) ++
    view.shape.imports.map (·.symbol)

/-- Disjoint ownership and symbol observations. Cut port names are separate
keys, so they still have to pass the interface check. -/
def Disjoint (left right : Footprint ABI Effect) : Prop :=
  (∀ f ∈ left.shape.members, f ∉ right.shape.members) ∧
  (∀ name ∈ left.symbols, name ∉ right.symbols)

instance (left right : Footprint ABI Effect) : Decidable (left.Disjoint right) := by
  unfold Disjoint
  infer_instance

/-- The interface checks port names and endpoints. Canonical keys are unique
by spelling and by member. Export rows for a spelling agree on target and ABI,
while each port keeps its own ingress scope and effect allowance. Import
contracts are keyed by cut port name and checked against their selected export
at binding time. -/
def Valid (view : Footprint ABI Effect) : Prop :=
  view.shape.Valid ∧
  (view.definitions.map (·.symbol)).Nodup ∧
  (view.definitions.map (·.member)).Nodup ∧
  (∀ d ∈ view.definitions, d.member ∈ view.shape.members) ∧
  (∀ d ∈ view.definitions, ∀ o ∈ view.shape.exports,
    d.symbol = o.symbol → d.member = o.cut.target) ∧
  (∀ o ∈ view.shape.exports, ∀ p ∈ view.shape.exports,
    o.symbol = p.symbol → o.cut.target = p.cut.target ∧ o.abi = p.abi) ∧
  (∀ w ∈ view.shape.wires, ∀ v ∈ view.shape.wires,
    w.caller = v.caller → w.site = v.site → w.target = v.target)

instance [DecidableEq ABI] [DecidableEq Effect] (view : Footprint ABI Effect) :
    Decidable view.Valid := by
  unfold Valid
  infer_instance

/-- Inclusion of observed rows, ignoring order and multiplicity. -/
def Subset (view upper : Footprint ABI Effect) : Prop :=
  view.rows.Subset upper.rows

/-- Union of observations. Shared rows agree in full. Validity checks that
unequal rows can coexist under the ownership, port and wire keys. -/
def merge [DecidableEq ABI] [DecidableEq Effect] (left right : Footprint ABI Effect) :
    Footprint ABI Effect :=
  ofRows (left.rows.merge right.rows)

def Compatible [DecidableEq ABI] [DecidableEq Effect] (left right : Footprint ABI Effect) : Prop :=
  Silmaril.Semantics.Footprint.Rows.Compatible (fun view => (ofRows view).Valid) left.rows right.rows

instance [DecidableEq ABI] [DecidableEq Effect] (left right : Footprint ABI Effect) :
    Decidable (left.Compatible right) := by
  change Decidable (left.Valid ∧ right.Valid ∧ (left.merge right).Valid)
  infer_instance

/-- A local join of interface observations in the row-inclusion preorder. -/
structure Join [DecidableEq ABI] [DecidableEq Effect] (left right : Footprint ABI Effect) : Type where
  compatible : left.Compatible right

variable [DecidableEq ABI] [DecidableEq Effect]

def Join.view (_joined : Join left right) : Footprint ABI Effect := left.merge right

def join? (left right : Footprint ABI Effect) : Option (Join left right) :=
  letI : DecidablePred (fun view : Rows ABI Effect => (ofRows view).Valid) :=
    fun view => inferInstanceAs (Decidable (ofRows view).Valid)
  (Silmaril.Semantics.Footprint.Rows.join? (fun view => (ofRows view).Valid) left.rows right.rows).map
    fun joined => ⟨joined.compatible⟩

/-- Definition keys are independent of visibility. The existing flattening
keeps members and effects, installs the selected wires, and recomputes ports. -/
def flatten (view : Footprint ABI Effect) {policy : LinkPolicy ABI Effect Place}
    (witness : LinkWitness view.shape policy) : Footprint ABI Effect :=
  { view with shape := witness.flatten }

/-- A checked application of the existing witness to the joined interface. -/
structure Linked (joined : Join left right) (policy : LinkPolicy ABI Effect Place) where
  witness : LinkWitness joined.view.shape policy
  valid : (joined.view.flatten witness).Valid

def Linked.view {joined : Join left right} {policy : LinkPolicy ABI Effect Place}
    (linked : Linked joined policy) : Footprint ABI Effect :=
  joined.view.flatten linked.witness

/-- Check the proposed bindings and placement with the supplied policy. The
flattened view must still satisfy the footprint checks, including agreement
of new wires with existing ones and with each other. -/
def Join.link? (joined : Join left right) (policy : LinkPolicy ABI Effect Place)
    [DecidablePred policy.permits] (placement : Place) (bindings : List (Binding ABI Effect))
    [Decidable (policy.placed placement bindings)] : Option (Linked joined policy) :=
  if checked : planValid joined.view.shape bindings ∧
      (∀ b ∈ bindings, policy.permits b) ∧ policy.placed placement bindings then
    let witness : LinkWitness joined.view.shape policy :=
      ⟨bindings, placement, checked.1, checked.2.1, checked.2.2⟩
    if valid : (joined.view.flatten witness).Valid then some ⟨witness, valid⟩ else none
  else none

end Footprint
end Silmaril.Semantics.FunctionBag

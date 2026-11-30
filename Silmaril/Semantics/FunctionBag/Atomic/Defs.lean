module

public import Silmaril.Semantics.FunctionBag.Defs

/-! A slice keeps the original function IDs and port contracts. The full
wire list and the order of the cut ports are carried by the assembly witness. -/

@[expose] public section

namespace Silmaril.Semantics.FunctionBag

variable {ABI Effect B R : Type} {s : Shape ABI Effect}

/-- A proposed member slice. Imports belong to the caller and exports to the
target, including site-scoped entries whose originating site is outside the slice.
The original effect bound is shared. -/
def Shape.slice (s : Shape ABI Effect) (members : List FunctionId) : Shape ABI Effect where
  members := members
  wires := s.wires.filter fun w => members.contains w.caller && members.contains w.target
  imports := s.imports.filter fun i => members.contains i.cut.fromSite.1
  exports := s.exports.filter fun o => members.contains o.cut.target
  effects := s.effects

def Shape.ownerSlice (s : Shape ABI Effect) (owner : Nat) : Shape ABI Effect :=
  s.slice (s.members.filter fun f => f.owner == owner)

def Shape.singleton (s : Shape ABI Effect) (f : FunctionId) : Shape ABI Effect :=
  s.slice [f]

/-- Original outgoing wires whose targets lie outside a slice. These still
refer to their original IDs and carry no inferred ABI or import name. -/
def Shape.outgoingWires (s : Shape ABI Effect) (members : List FunctionId) : List Wire :=
  s.wires.filter fun w => members.contains w.caller && !members.contains w.target

/-- Exact import targets whose definitions are absent from this inventory.
Imports with unknown targets are still open and retain their original rows. -/
def Shape.danglingImports (s : Shape ABI Effect) : List (Import ABI Effect) :=
  s.imports.filter fun i => i.cut.target.any fun f => !s.members.contains f

/-- Material without a member assignment stays with the assembly witness. -/
def Bag.slice (bag : Bag s B R) {members : List FunctionId} (included : members ⊆ s.members) :
    Bag (s.slice members) B R where
  body f := bag.body ⟨f.val, included f.property⟩
  residual := []

def Bag.ownerSlice (bag : Bag s B R) (owner : Nat) : Bag (s.ownerSlice owner) B R :=
  bag.slice List.filter_sublist.subset

def Bag.singleton (bag : Bag s B R) (f : {f // f ∈ s.members}) :
    Bag (s.singleton f.val) B R :=
  bag.slice (fun _ h => List.mem_singleton.mp h ▸ f.property)

/-- The selected member of a singleton definition slice. -/
def Bag.singletonBody {f : FunctionId} (bag : Bag (s.singleton f) B R) : B :=
  bag.body ⟨f, by simp [Shape.singleton, Shape.slice]⟩

/-- Assembly data shared by the singletons. Port names recover the original
interleaving without storing the original port payloads. -/
structure Shape.Wiring (Effect : Type) where
  members : List FunctionId
  wires : List Wire
  importOrder : List String
  exportOrder : List String
  effects : List Effect

def Shape.wiring (s : Shape ABI Effect) : Shape.Wiring Effect :=
  ⟨s.members, s.wires, s.imports.map (·.cut.name), s.exports.map (·.cut.name), s.effects⟩

/-- Assemble port payloads from the member slices in the prescribed name order.
This is a raw assembly operation. The round-trip theorem uses the original valid
inventory and its own singleton slices. Missing names are skipped and a lookup
uses the first matching row. -/
def Shape.Wiring.recompose (w : Shape.Wiring Effect)
    (parts : {f // f ∈ w.members} → Shape ABI Effect) : Shape ABI Effect :=
  let imports := w.members.attach.flatMap fun f => (parts f).imports
  let exports := w.members.attach.flatMap fun f => (parts f).exports
  ⟨w.members, w.wires,
    w.importOrder.filterMap fun name => imports.find? fun i => i.cut.name == name,
    w.exportOrder.filterMap fun name => exports.find? fun o => o.cut.name == name,
    w.effects⟩

/-- Read the definition from each corresponding slice and supply the original
unassigned material separately. -/
def Bag.recompose (w : Shape.Wiring Effect) (parts : {f // f ∈ w.members} → Shape ABI Effect)
    (atoms : ∀ f, Bag (parts f) B R)
    (member : ∀ f, f.val ∈ (parts f).members) (residual : List R) :
    Bag (w.recompose parts) B R :=
  ⟨fun f => (atoms f).body ⟨f.val, member f⟩, residual⟩

end Silmaril.Semantics.FunctionBag

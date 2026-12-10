module

public import Silmaril.Logic.Lem.Datatype.Source.Groups.Thms
public import Silmaril.Logic.Lem.Datatype.Adapter.Instance.Thms
public import Silmaril.Logic.Lem.Elaboration.Defs

/-! # Datatype carriers prepared before file linking -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration

/-- A schema fixes the entire recursive family, including field order. -/
structure Schema where
  header : Header
  group : Group header

def schema {path E ds} (b : Source.Batch path E ds) : Schema := ⟨_, b.group⟩

def Schema.protectedHeads (g : Schema) := List.ofFn g.header.head ++ g.header.old

/-- The environment remembers already allocated names. Visibility is
recomputed from the lexical scope each time a group is checked. -/
structure Family where
  first : Key
  before : Source.Env
  schema : Schema

structure Prepared where
  types : TypeModel
  builtins : List TypeCtor
  ledger : Source.Env
  families : List Family
  realizes : ∀ g ∈ families, g.schema.group.Realizes types
  covers : ∀ g ∈ families, g.schema.protectedHeads ⊆ ledger.heads

def Prepared.empty (I : TypeModel) (E : Source.Env := .initial)
    (builtins : List TypeCtor := scalarTypes) : Prepared :=
  ⟨I, builtins, E, [], by simp, by simp⟩

/-- Every operation lives in the common basis, including all size instances
and the unnamed pattern destructors. Its use still requires lexical resolution. -/
def basis (D : TypeModel) : Basis D where
  frag := ⟨fun s => Σ g : {g : Schema // g.group.Realizes D}, g.val.group.Sym s⟩
  reference s c := c.1.property.model s c.2

def inclusion {D : TypeModel} {H : Header} {G : Group H} (h : G.Realizes D) :
    Pattern.Includes (basis D).reference h.model :=
  ⟨fun _ c => ⟨⟨⟨H, G⟩, h⟩, c⟩, rfl⟩

def fieldNames (ds : List Surface.TypeDef) : List String :=
  ds.flatMap fun d => match d.body with | .record xs => Source.names xs | _ => []

def constructorNames (ds : List Surface.TypeDef) : List String :=
  ds.flatMap fun d => match d.body with | .variant xs => Source.names xs | _ => []

/-- Fields have a separate namespace in Lem. A field prefix takes
precedence over a module prefix when splitting projections. -/
def localField (ns : Namespace) (x : String) : Option Key :=
  ns.symbols.sources.findSome? fun (k, node) => match node with
    | .types ds => if k.getLast? == some x && (fieldNames ds).contains x then some k else none
    | _ => none

def fieldAt (ns : Namespace) : Key → Option Key
  | [] => none
  | [x] => localField ns x
  | x :: y :: xs => (ns.modules.lookup x).bind fun m => fieldAt m (y :: xs)

def ctorKey (ns : Namespace) (p : Surface.Path) := ns.constructorAt (components p)
def fieldKey (ns : Namespace) (p : Surface.Path) := fieldAt ns (components p)

end Silmaril.Logic.Lem.Datatype.Adapter

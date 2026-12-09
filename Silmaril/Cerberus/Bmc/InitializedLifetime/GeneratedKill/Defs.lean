module

public import Silmaril.Cerberus.Bmc.CoreActionMetadata.Defs
public import Silmaril.Cerberus.Bmc.InitializedLifetime.Carrier.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedLifetime.GeneratedKill

open Core Core.Dynamics Preexec PreexecCat GlobalScalarInit CoreActionMetadata

variable {σ : Type}
variable {file : TypedFile} {conversion fn : Sym} {o : Observations} {ambient : Env}

/-- Look up nodes using the same child paths as `CoreActionMetadata.occurrences`. -/
def nodeAt : CoreAdapter.Path → Body → Option Body
  | [], e => some e
  | 0 :: rest, .mk _ (.let_ _ _ e) | 0 :: rest, .mk _ (.bound e) => nodeAt rest e
  | i :: rest, .mk _ (.wseq _ x y) | i :: rest, .mk _ (.sseq _ x y)
  | i :: rest, .mk _ (.if_ _ x y) | i :: rest, .mk _ (.par [x, y]) =>
    match i with
    | 0 => nodeAt rest x
    | 1 => nodeAt rest y
    | _ => none
  | _, _ => none

/-- Reuse the exact weak-bind parser, including the source symbol and the
load's operand. An enclosing Boolean let must not shadow the source key. -/
def admitRead (p : BodyRead.Prepared file conversion fn o ambient)
    (ρ : CoreGuard.Bindings Sym σ) (body : Body) : Bool :=
  (ρ p.load.globalRef).isNone &&
    decide (BodyRead.loadBody p.load.procedureLoc p.load.marker body = some p.load)

/-- A separate classifier for the symbol-Kill case admitted by the taint pass.
The metadata and exact symbol come from the same occurrence. -/
def killLeaf : ActionId → PolarizedAction Codec.wireModel Unit BaseType Sym → Option (Entry × Sym)
  | id, .mk pol (.mk _ _ (.kill _ (.mk _ _ (.sym ptr)))) => some (⟨id, polarityTag pol, .kill⟩, ptr)
  | _, _ => none

/-- The only producer opting into symbol-Kill admission. Ordinary scoped
lowering and shared static classification keep their original domains. -/
def generate (p : BodyRead.Prepared file conversion fn o ambient)
    (ρ : CoreGuard.Bindings Sym σ) (idAt : Ids) (body : Body)
    (deps : DependencyCandidates) : Option (Generated σ) := do
  let rows ← (occurrences [] body).mapM fun (path, act) => do
    let id ← idAt path
    let entry ← ((killLeaf id act).map Prod.fst).orElse (fun _ => classify id act)
    return (path, entry)
  let checked ← (ScopedBody.certify ρ [] body (admitRead p)).toOption
  let facts := checked.val.facts fun path _ => Entries.leafAt rows path
  let preexec ← (CoreAdapter.lowerPreexec facts body deps (allowSymbolKill := true)).toOption
  if h : rows.map (Entry.signature ∘ Prod.snd) = (allActions preexec).map (fun a => (a.id, a.polarity)) then
    some ⟨preexec, rows, h⟩
  else none

/-- The scoped generator places every row in the ordinary partition. This
adapter uses its derived roles; it does not accept a separate role table. -/
def source (g : Generated σ) (unique : idsUnique g.preexec) (tid : Nat) : Carrier.Source g.preexec :=
  ⟨unique, fun i => ⟨.ordinary tid, (g.entry i).form⟩, fun _ => .ptrValidForDeref⟩

/-- Look up the syntax at the selected row's path, not by pointer equality.
The environment is supplied at the occurrence; this does not run the Kill. -/
def operand (body : Body) (g : Generated σ) (k : Vertex g.preexec) : Option Sym :=
  let row := g.row k
  do
    let act ← (occurrences [] body).lookup row.1
    let (entry, ptr) ← killLeaf row.2.id act
    if entry == row.2 then some ptr else none

/-- Require the selected head to be the right child of the actual prepared
reader node, not merely an action with a matching ID and read role. -/
def isPreparedRow (body : Body) (g : Generated σ) (a : Vertex g.preexec)
    (p : BodyRead.Prepared file conversion fn o ambient) : Bool :=
  let path := (g.row a).1
  let parent := path.dropLast
  path == parent ++ [1] &&
    ((nodeAt parent body).any fun e =>
      decide (BodyRead.loadBody p.load.procedureLoc p.load.marker e = some p.load))

/-- Read a pair of generated vertices, using the operand at the Kill's path. -/
def checkAt (body : Body) (g : Generated σ) (unique : idsUnique g.preexec) (tid : Nat)
    (v : σ) (hb : Cat.Matrix (ids g.preexec).length)
    (p : BodyRead.Prepared file conversion fn o ambient) (a k : Vertex g.preexec) (env : Env) :
    Option Bool := do
  if !isPreparedRow body g a p then none else pure ()
  let ptr ← operand body g k
  Carrier.checkLoadPair (source g unique tid) v hb p a k env ptr

/-- Generate roles, IDs and guards from a scoped typed body. Recover the Kill
operand from its occurrence and feed it to the existing checked predicate. -/
def check (body : Body) (ρ : CoreGuard.Bindings Sym σ) (idAt : Ids)
    (deps : DependencyCandidates) (tid : Nat) (v : σ)
    (checkOn : (g : Generated σ) → Option (Cat.Matrix (ids g.preexec).length ×
      Vertex g.preexec × Vertex g.preexec × Env))
    (p : BodyRead.Prepared file conversion fn o ambient) : Option Bool := do
  let g ← generate p ρ idAt body deps
  if h : (ids g.preexec).Nodup then
    let (hb, a, k, env) ← checkOn g
    checkAt body g h tid v hb p a k env
  else none

end Silmaril.Cerberus.Bmc.InitializedLifetime.GeneratedKill

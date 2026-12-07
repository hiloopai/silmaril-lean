module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine

open Core CoreAdapter TypedBranch

/-- The selected local continuation, using post-SSA symbols and expression
annotations. `BmcSSA` rewrites the inline-map entry, not the argument in
the retained `Erun`; the actual converter operand comes from that entry. -/
structure Spine where
  load : Load
  loadId : Nat
  weakId : Nat
  boundId : Nat
  runId : Nat
  inlineId : Nat
  argumentId : Nat
  receiver : Sym
  argument : Sym
  converter : Sym
  useReceiver : argument.key = receiver.key

def uid (as : List Annot) : Option Nat :=
  match as.filterMap (fun | .bmc (.id i) => some i | _ => none) with
  | [i] => some i
  | _ => none

/-- Inspect the exact `Esseq` subtree: a named loaded-int receiver takes the
result of a bound weak-pointer Load, then is fed to the signed-int converter.
This selects a subtree; it does not admit its enclosing procedure to Prepared. -/
def select (root : Body) (path : Path) (loc : Loc) (marker : Option Nat)
    (converter : Sym) (inlineBody : Nat → Option Body) : Option Spine := do
  let .mk _ (.sseq (.mk _ (.base (some receiver, .loaded .integer)))
    (.mk boundAnn (.bound inner))
    (.mk runAnn (.run () _ [.mk _ (.loaded .integer) (.call (.sym savedCallee)
      [.mk _ .ctype (.val (.ctype (.mk _ (.basic (.integer (.signed .int)))))),
        .mk _ (.loaded .integer) (.sym _)])]))) ← Skeleton.atPath path root | none
  let load ← loadBody loc marker inner
  let l ← uid load.loadAnn
  let w ← uid load.bodyAnn
  let b ← uid boundAnn
  let r ← uid runAnn
  let .mk inlineAnn (.pure (.mk _ (.loaded .integer) (.call (.sym callee)
    [.mk _ .ctype (.val (.ctype (.mk _ (.basic (.integer (.signed .int)))))),
      .mk argAnn (.loaded .integer) (.sym argument)]))) ← inlineBody r | none
  let inl ← uid inlineAnn
  let a ← uid argAnn
  if key : argument.key = receiver.key then
    if callee.key == converter.key && savedCallee.key == callee.key &&
        load.pointer.key == load.binder.key && receiver.key != load.binder.key &&
        ([l,w,b,r,inl,a].eraseDups.length == 6) then
      some ⟨load, l, w, b, r, inl, a, receiver, argument, callee, key⟩
    else none
  else none

/-- Projection of the translation maps and named BindLet equalities. `Ref`
represents term identity, not the interpretation of a term. The read row
projects the source UID and result handle of the emitted translation.
This checker does not construct or authenticate these maps. -/
structure Maps (Ref : Type) (n : Nat) where
  localUid : Fin n → Option Nat
  read : Fin n → Option (Nat × Ref)
  inlineBody : Nat → Option Body
  expr : Nat → Option Ref
  /-- Lowered operand keyed by the retained actual's UID. A PEcall may
  translate its expansion without visiting that actual in `expr_map`. -/
  operand : Nat → Option Ref
  sym : Digest × Nat → Option Ref
  binds : List (Ref × Ref)

/-- The equations for `BmcZ3`'s weak (right result) and bound forwarding,
`BmcBind`'s named strong binding, and the converter argument's SSA symbol.
The reindex is from local order to emitted Event order. -/
structure Link {Ref : Type} [DecidableEq Ref] {n : Nat} (m : Maps Ref n)
    (s : Spine) (e : Fin n ≃ Fin n) (i : Fin n) where
  scalar : Ref
  receiver : Ref
  distinct : scalar ≠ receiver
  localRead : m.localUid i = some s.loadId
  emitted : m.read (e i) = some (s.loadId, scalar)
  loadExpr : m.expr s.loadId = some scalar
  weakExpr : m.expr s.weakId = some scalar
  boundExpr : m.expr s.boundId = some scalar
  receiverSym : m.sym s.receiver.key = some receiver
  argumentExpr : m.operand s.argumentId = some receiver
  immediate : m.binds.filter (fun q => q.1 == receiver) = [(receiver, scalar)]

def link {Ref : Type} [DecidableEq Ref] {n : Nat} (m : Maps Ref n)
    (s : Spine) (e : Fin n ≃ Fin n) (i : Fin n) : Option (Link m s e i) := do
  let some (_, x) := m.read (e i) | none
  let some y := m.sym s.receiver.key | none
  if h : x ≠ y ∧ m.localUid i = some s.loadId ∧ m.read (e i) = some (s.loadId,x) ∧
      m.expr s.loadId = some x ∧ m.expr s.weakId = some x ∧ m.expr s.boundId = some x ∧
      m.sym s.receiver.key = some y ∧ m.operand s.argumentId = some y ∧
      m.binds.filter (fun q => q.1 == y) = [(y,x)] then
    let ⟨distinct,site,event,load,weak,bound,symbol,arg,bind⟩ := h
    some ⟨x,y,distinct,site,event,load,weak,bound,symbol,arg,bind⟩
  else none

structure Certificate {Ref : Type} [DecidableEq Ref] {n : Nat} (m : Maps Ref n)
    (root : Body) (path : Path) (loc : Loc) (marker : Option Nat) (converter : Sym)
    (e : Fin n ≃ Fin n) (i : Fin n) where
  spine : Spine
  selected : select root path loc marker converter m.inlineBody = some spine
  linked : Link m spine e i

def check {Ref : Type} [DecidableEq Ref] {n : Nat} (m : Maps Ref n)
    (root : Body) (path : Path) (loc : Loc) (marker : Option Nat) (converter : Sym)
    (e : Fin n ≃ Fin n) (i : Fin n) : Option (Certificate m root path loc marker converter e i) :=
  match h : select root path loc marker converter m.inlineBody with
  | none => none
  | some s => (link m s e i).map (⟨s, h, ·⟩)

/-- A root selected from a construction list and independently matched in the
original solver assertion list. Slots are zero-based in their respective lists. -/
structure Slots (Ref : Type) where
  constructionSlot : Nat
  assertionSlot : Nat
  construction : Ref
  asserted : Ref

structure Roots (Ref : Type) where
  common : Slots Ref
  binding : Slots Ref
  commonPayload : Ref
  bindingLhs : Ref
  bindingRhs : Ref

/-- Equality of the reported native reference classes. This does not
reconstruct the assertion lists or authenticate the native report. Changing
only a slot ordinal cannot affect `attach`; it compares the reported roots,
not an assertion looked up by that ordinal. -/
structure Attached {Ref : Type} [DecidableEq Ref] {n : Nat} {m : Maps Ref n}
    {s : Spine} {e : Fin n ≃ Fin n} {i : Fin n} (l : Link m s e i) (r : Roots Ref) : Prop where
  commonRoot : r.common.asserted = r.common.construction
  bindingRoot : r.binding.asserted = r.binding.construction
  payload : r.commonPayload = l.scalar
  lhs : r.bindingLhs = l.receiver
  rhs : r.bindingRhs = l.scalar

def attach {Ref : Type} [DecidableEq Ref] {n : Nat} {m : Maps Ref n}
    {s : Spine} {e : Fin n ≃ Fin n} {i : Fin n} (l : Link m s e i) (r : Roots Ref) :
    Option (PLift (Attached l r)) :=
  if h : r.common.asserted = r.common.construction ∧ r.binding.asserted = r.binding.construction ∧
      r.commonPayload = l.scalar ∧ r.bindingLhs = l.receiver ∧ r.bindingRhs = l.scalar then
    let ⟨common, binding, payload, lhs, rhs⟩ := h
    some ⟨⟨common,binding,payload,lhs,rhs⟩⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine

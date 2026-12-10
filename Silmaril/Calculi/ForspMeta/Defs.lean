module

public import Silmaril.Calculi.Forsp.Reference
public import Silmaril.Calculi.Forsp.Spec

/-!
# Data interface for a Forsp self-interpreter

Guest objects are opaque host literals, even when they are callable.
The host has structural allocation and no private mutable state.
-/

@[expose] public section
namespace Silmaril.Calculi.ForspMeta
open Forsp

variable {S D P W : Type}

/-- A bounded guest semantics realized by a Forsp host. This compares
sets of observations at every sufficient host budget. Only successful
host returns count, even when the encoded guest result is a fault. -/
def Realizes {X Y : Type} [DecidableEq S] (guest : Nat → X → Y → Prop)
    (host : Rules S W) (prims : PrimSpec S D P W)
    (load : Nat → X → ListConfig S D P W) (observe : ListStore S D P W → Option Y)
    (limit : Nat → Nat) : Prop :=
  ∀ n m x y, limit n ≤ m →
    (guest n x y ↔ ∃ st, Within host prims m (load n x) (.done st) ∧ observe st = some y)

/-- Lift a store observation through a successful intermediate execution. -/
def onDone {Y : Type} (obs : ListStore S D P W → Option Y) : ListResult S D P W → Option Y
  | .done st => obs st
  | _ => none

/-- Each field that the interpreter manipulates has a separate data tag. -/
inductive Cell (S D P W : Type) where
  | value (v : Obj S D P)
  | env (e : Env S D P)
  | frames (k : List (Obj S D P × Env S D P))
  | store (s : ListStore S D P W)
  | ctrl (c : Control S D P)
  | action (a : Action S D P)
  | fault (e : Fault S)
  | result (r : ListResult S D P W)
  | num (n : Nat)
  | bit (b : Bool)

/-- Data operations. None can transfer control to a host or guest computation. -/
inductive Word where
  | drop | nip | swap | rot | bury | roll4 | sink4 | over | third
  | zero | pred | isCode | isNil | isPair | isSymbol | isQuote | isList
  | isClosure | isPrim | isEmpty | isNext | isForce | isCompute
  | unmore | uncode | unforce | unpair | unclose | unframe
  | payload | reason | getEnv | setEnv | put | find | alloc | invoke
  | close | frame | code | force | more | done | error | missing | improper | unbound
  deriving DecidableEq, Repr

def Word.all : List Word :=
  [.drop, .nip, .swap, .rot, .bury, .roll4, .sink4, .over, .third,
   .zero, .pred, .isCode, .isNil, .isPair, .isSymbol, .isQuote, .isList,
   .isClosure, .isPrim, .isEmpty, .isNext, .isForce, .isCompute,
   .unmore, .uncode, .unforce, .unpair, .unclose, .unframe,
   .payload, .reason, .getEnv, .setEnv, .put, .find, .alloc, .invoke,
   .close, .frame, .code, .force, .more, .done, .error, .missing, .improper, .unbound]

inductive Op where
  | pop | select | word (w : Word)
  deriving DecidableEq, Repr

inductive Name where
  | quote | fn | op (p : Op)
  deriving DecidableEq, Repr

abbrev Val (S D P W : Type) := Obj Name (Cell S D P W) Op
abbrev State (S D P W : Type) := ListStore Name (Cell S D P W) Op Unit

def rules : Rules Name Unit := { quote := .quote }

def bindings : Env Name (Cell S D P W) Op :=
  (.op .pop, .prim .pop) :: (.op .select, .prim .select) ::
    Word.all.map fun w => (.op (.word w), .prim (.word w))

/-- Stack effects are written top first. Tags leave their input in place.
`invoke` only supplies the reply to one primitive request. In particular it
has no access to the code tail, saved frames or fuel. -/
def operate [DecidableEq S] (g : Rules S W) (h : ListHandler S D P W)
    (w : Word) (xs : List (Val S D P W)) : Option (List (Val S D P W)) :=
  let test (b : Bool) := some (Obj.data (.bit b) :: xs)
  match w, xs with
  | .drop, _ :: t => some t
  | .nip, a :: _ :: t => some (a :: t)
  | .swap, a :: b :: t => some (b :: a :: t)
  | .rot, a :: b :: c :: t => some (c :: a :: b :: t)
  | .bury, a :: b :: c :: t => some (b :: c :: a :: t)
  | .roll4, a :: b :: c :: d :: t => some (d :: a :: b :: c :: t)
  | .sink4, a :: b :: c :: d :: t => some (b :: c :: d :: a :: t)
  | .over, _ :: b :: _ => some (b :: xs)
  | .third, _ :: _ :: c :: _ => some (c :: xs)
  | .zero, .data (.num n) :: _ => test (n == 0)
  | .pred, .data (.num n) :: t => some (.data (.num n.pred) :: t)
  | .isCode, .data (.ctrl c) :: _ => test (c matches .code _)
  | .isNil, .data (.value v) :: _ => test (v matches .nil)
  | .isPair, .data (.value v) :: _ => test (v matches .pair ..)
  | .isSymbol, .data (.value v) :: _ => test (v matches .sym _)
  | .isQuote, .data (.value (.sym x)) :: _ => test (decide (x = g.quote))
  | .isList, .data (.value v) :: _ => test v.isSpine
  | .isClosure, .data (.value v) :: _ => test (v matches .closure ..)
  | .isPrim, .data (.value v) :: _ => test (v matches .prim _)
  | .isEmpty, .data (.frames k) :: _ => test k.isEmpty
  | .isNext, .data (.action a) :: _ => test (a matches .next)
  | .isForce, .data (.action a) :: _ => test (a matches .force _)
  | .isCompute, .data (.action a) :: _ => test (a matches .compute _)
  | .unmore, .data (.result (.more c)) :: t =>
    some (.data (.ctrl c.ctrl) :: .data (.store c.store) :: .data (.frames c.kont) :: t)
  | .uncode, .data (.ctrl (.code body)) :: t => some (.data (.value body) :: t)
  | .unforce, .data (.ctrl (.force v rest)) :: t =>
    some (.data (.value v) :: .data (.value rest) :: t)
  | .unpair, .data (.value (.pair a d _)) :: t =>
    some (.data (.value a) :: .data (.value d) :: t)
  | .unclose, .data (.value (.closure body env _)) :: t =>
    some (.data (.value body) :: .data (.env env) :: t)
  | .unframe, .data (.frames ((rest, env) :: k)) :: t =>
    some (.data (.value rest) :: .data (.env env) :: .data (.frames k) :: t)
  | .payload, .data (.action (.force v)) :: t
  | .payload, .data (.action (.compute v)) :: t => some (.data (.value v) :: t)
  | .reason, .data (.action (.fail e)) :: t => some (.data (.fault e) :: t)
  | .getEnv, .data (.store s) :: t => some (.data (.env s.env) :: t)
  | .setEnv, .data (.env env) :: .data (.store s) :: t =>
    some (.data (.store { s with env }) :: t)
  | .put, .data (.value v) :: .data (.store s) :: t =>
    some (.data (.store { s with stack := v :: s.stack }) :: t)
  | .find, .data (.value (.sym x)) :: .data (.store s) :: t =>
    match lookup x s.env with
    | none => test false
    | some v => some (.data (.bit true) :: .data (.value v) :: .data (.store s) :: t)
  | .alloc, .data (.store s) :: t =>
    let a := g.alloc s.world
    some (.data (.num a.1) :: .data (.store { s with world := a.2 }) :: t)
  | .invoke, .data (.value (.prim p)) :: .data (.store s) :: t =>
    let reply := h p s
    some (.data (.action reply.1) :: .data (.store reply.2) :: t)
  | .close, .data (.value v) :: .data (.env e) :: .data (.num i) :: t =>
    some (.data (.value (.closure v e i)) :: t)
  | .frame, .data (.value rest) :: .data (.frames k) :: .data (.env e) :: t =>
    some (.data (.frames ((rest, e) :: k)) :: t)
  | .code, .data (.value v) :: t => some (.data (.ctrl (.code v)) :: t)
  | .force, .data (.value v) :: .data (.value rest) :: t =>
    some (.data (.ctrl (.force v rest)) :: t)
  | .more, .data (.ctrl ctrl) :: .data (.store st) :: .data (.frames k) :: t =>
    some (.data (.result (.more ⟨ctrl, st, k⟩)) :: t)
  | .done, .data (.store st) :: t => some (.data (.result (.done st)) :: t)
  | .error, .data (.fault e) :: .data (.store st) :: t =>
    some (.data (.result (.error e st)) :: t)
  | .missing, _ => some (.data (.fault .missingQuote) :: xs)
  | .improper, _ => some (.data (.fault .improperCode) :: xs)
  | .unbound, .data (.value (.sym x)) :: t => some (.data (.fault (.unbound x)) :: t)
  | _, _ => none

/-- Selection moves *arbitrary* host values. Only a subsequent Forsp symbol
call can enter the selected thunk. -/
def handler [DecidableEq S] (g : Rules S W) (h : ListHandler S D P W) :
    ListHandler Name (Cell S D P W) Op Unit := fun p st =>
  let bad := (Action.fail (.primitive "ill-typed interpreter stack"), st)
  match p with
  | .pop => popName st
  | .select =>
    match st.stack with
    | no :: yes :: .data (.bit b) :: t =>
      (.next, { st with stack := (if b then yes else no) :: t })
    | _ => bad
  | .word w =>
    match operate g h w st.stack with
    | some stack => (.next, { st with stack })
    | none => bad

end Silmaril.Calculi.ForspMeta

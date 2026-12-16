module

public import Silmaril.Machine.MemInterface.V2.Sail.Alloc.Models.Defs
public import Silmaril.Machine.MemInterface.Supported.Defs
public import Silmaril.SSA.Krishnaswami.Lab.Syntax.Defs

/-!
# A typed allocator dialect for Neel Krishnaswami's λ_lab

The signature and finite interpreter below are new. The intrinsically
typed terms and regions come from Krishnaswami's ssa-v2.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Alloc.Dialect

inductive SortName where
  | ptr | i32 | u64 | byte

abbrev Ty := SSA.Ty SortName

def Value : Ty → Type
  | .unit => Unit
  | .zero => Empty
  | .prod a b => Value a × Value b
  | .sum a b => Value a ⊕ Value b
  | .base .ptr => Ptr
  | .base .i32 => BitVec 32
  | .base .u64 => BitVec 64
  | .base .byte => BitVec 8

inductive Prim where
  | malloc | malloc64 | realloc | realloc64 | free | msize | calloc | load | store
  deriving DecidableEq, Repr

def Prim.src : Prim → Ty
  | .malloc => .base .i32
  | .malloc64 => .base .u64
  | .realloc => .prod (.base .ptr) (.base .i32)
  | .realloc64 => .prod (.base .ptr) (.base .u64)
  | .free | .msize | .load => .base .ptr
  | .calloc => .prod (.base .u64) (.base .u64)
  | .store => .prod (.base .ptr) (.base .byte)

def Prim.trg : Prim → Ty
  | .free | .store => .unit
  | .msize => .base .u64
  | .load => .base .byte
  | _ => .base .ptr

inductive PureOp where
  | isNull | advance | borrow

def PureOp.src : PureOp → Ty
  | .advance => .prod (.base .ptr) (.base .u64)
  | _ => .base .ptr

def PureOp.trg : PureOp → Ty
  | .isNull => .sum .unit .unit
  | _ => .base .ptr

def PureOp.eval : (p : PureOp) → Value p.src → Value p.trg
  | .isNull, none => .inl ()
  | .isNull, some _ => .inr ()
  | .advance, (x, n) => Option.map (fun r => Ref.advance r (BitVec.toNat n)) x
  | .borrow, x => Option.map Ref.borrow x

abbrev sig : SSA.Sig :=
  ⟨SortName, PureOp, Prim, PureOp.src, PureOp.trg, Prim.src, Prim.trg⟩

abbrev calls : Interface :=
  ⟨(f : Prim) × Value f.src, fun c => Except Fault (Value c.1.trg)⟩

abbrev full := Extension.sum (Extension.sum memory api) callocAPI

/-- The tag distinguishes the extra array operation from the SQLite API. -/
def encodeCmd : calls.Cmd → full.Cmd
  | ⟨.malloc, n⟩ => .inl (.inr (.malloc n))
  | ⟨.malloc64, n⟩ => .inl (.inr (.malloc64 n))
  | ⟨.realloc, (x, n)⟩ => .inl (.inr (.realloc x n))
  | ⟨.realloc64, (x, n)⟩ => .inl (.inr (.realloc64 x n))
  | ⟨.free, x⟩ => .inl (.inr (.free x))
  | ⟨.msize, x⟩ => .inl (.inr (.msize x))
  | ⟨.calloc, a⟩ => .inr a
  | ⟨.load, x⟩ => .inl (.inl (.load x))
  | ⟨.store, (x, b)⟩ => .inl (.inl (.store x b))

def decodeCmd : full.Cmd → calls.Cmd
  | .inl (.inr (.malloc n)) => ⟨.malloc, n⟩
  | .inl (.inr (.malloc64 n)) => ⟨.malloc64, n⟩
  | .inl (.inr (.realloc x n)) => ⟨.realloc, (x, n)⟩
  | .inl (.inr (.realloc64 x n)) => ⟨.realloc64, (x, n)⟩
  | .inl (.inr (.free x)) => ⟨.free, x⟩
  | .inl (.inr (.msize x)) => ⟨.msize, x⟩
  | .inr a => ⟨.calloc, a⟩
  | .inl (.inl (.load x)) => ⟨.load, x⟩
  | .inl (.inl (.store x b)) => ⟨.store, (x, b)⟩

def encode : Interface.Hom calls full where
  cmdMap := encodeCmd
  replyMap := by rintro ⟨f, x⟩ r; cases f <;> exact r

def decode : Interface.Hom full calls where
  cmdMap := decodeCmd
  replyMap := by rintro ((a | op) | arr) r <;> first | exact r | cases a <;> exact r | cases op <;> exact r

/-- A deterministic choice function can depend on the heap and the typed request. -/
abbrev machine (p : Policy) (pick : Heap → full.Cmd → Choice) : StepCat.StepModel full where
  State := Heap
  step s c :=
    let d := pick s c
    match c with
    | .inl (.inl a) => access p.unwritten s d.byte a
    | .inl (.inr op) => run p s d op
    | .inr a => calloc p s d a

def Env : SSA.Ctx sig → Type
  | [] => Unit
  | t :: ts => Value t × Env ts

variable {Γ : SSA.Ctx sig} {B : sig.Ty}

def lookup {Γ : SSA.Ctx sig} {B : sig.Ty} : SSA.Var (S := sig) Γ B → Env Γ → Value B
  | .z, e => e.1
  | .s i, e => lookup i e.2

def evalAux {ε : SSA.Eff} {Γ : SSA.Ctx sig} {B : sig.Ty} :
    SSA.Tm sig ε Γ B → ε = .pure → Env Γ → Value B
  | .var i, _, e => lookup i e
  | .unit, _, _ => ()
  | .pop f a, h, e => f.eval (evalAux a h e)
  | .let_ a b, h, e => evalAux b h (evalAux a h e, e)
  | .pair a b, h, e => (evalAux a h e, evalAux b h e)
  | .letpair a b, h, e => let v := evalAux a h e; evalAux b h (v.2, v.1, e)
  | .inl a, h, e => .inl (evalAux a h e)
  | .inr a, h, e => .inr (evalAux a h e)
  | .case a l r, h, e => Sum.elim (fun x => evalAux l h (x, e)) (fun y => evalAux r h (y, e)) (evalAux a h e)
  | .abort a, h, e => Empty.elim (evalAux a h e)

def eval (a : SSA.Tm sig .pure Γ B) (e : Env Γ) : Value B := evalAux a rfl e

inductive Exit (α : Type) where
  | done (value : α)
  | fault (reason : Fault)
  | unsupported
  deriving DecidableEq, Repr

abbrev Region (Γ : SSA.Ctx sig) (B : sig.Ty) := SSA.Reg sig Γ (.arr B)

/-- Stoup returns, pure bindings, case splits and effectful bindings.
A fault ends the tree immediately. Other label computations are unsupported. -/
def lower {Γ : SSA.Ctx sig} {B : sig.Ty} : Region Γ B → Env Γ → Free.FreeI calls (Exit (Value B))
  | .app .stoup a, e => .ret (.done (eval a e))
  | .op f a k, e => .request ⟨f, eval a e⟩ fun
    | .error err => .ret (.fault err)
    | .ok v => lower k (v, e)
  | .let_ a k, e => lower k (eval a e, e)
  | .letpair a k, e => let v := eval a e; lower k (v.2, v.1, e)
  | .case a l r, e => Sum.elim (fun x => lower l (x, e)) (fun y => lower r (y, e)) (eval a e)
  | .abort a, e => Empty.elim (eval a e)
  | _, _ => .ret .unsupported

def execute (p : Policy) (pick : Heap → full.Cmd → Choice) (b : Region Γ B) (e : Env Γ)
    (s : Heap) : Exit (Value B) × Heap :=
  Supported.run (machine p pick) (Supported.translate encode (lower b e)) s

/-- Feed a fresh choice to each instruction. Unlike a fixed choice function,
even two reads in the same state can receive different unspecified bytes. -/
def outcomes {α : Type} (p : Policy) : Free.FreeI full α → Heap → α → Heap → Prop
  | .ret a, s, x, u => x = a ∧ u = s
  | .request c k, s, x, u => ∃ d : Choice,
    let out := (machine p (fun _ _ => d)).step s c
    outcomes p (k out.1) out.2 x u

/-- Sequential may-UB. A reachable UB marker admits every result and final
heap. Overflow is a defined error. Unsupported syntax has no defined result. -/
def admits {α : Type} (p : Policy) (tree : Free.FreeI full (Exit α))
    (s : Heap) (x : Except Fault α) (u : Heap) : Prop :=
  (∃ v h, outcomes p tree s (.fault (.ub v)) h) ∨
    match x with
    | .ok a => outcomes p tree s (.done a) u
    | .error .overflow => outcomes p tree s (.fault .overflow) u
    | .error (.ub _) => False

/-- Residual request trees can run under the existing interleaving scheduler.
There is no private transition around a blocked request or out of a return. -/
def cursor (T α : Type) : Control.Program calls T (Free.FreeI calls α) where
  silent _ _ _ := False
  issue q _ c r q' := ∃ k, q = .request c k ∧ q' = k r

/-- Single-threaded relational execution with actual scheduler replies. -/
def follows {T α : Type} (p : Policy) (t : T) :
    Free.FreeI full α → Heap → α → Heap → Prop
  | .ret a, s, x, u => x = a ∧ u = s
  | .request c k, s, x, u => ∃ r e v,
    (arrayModel p T).handle t c r e s v ∧ follows p t (k r) v x u

/-- Minimal observation distinguishing unspecified values from may-UB. -/
def readOnce (r : Ref) : Free.FreeI full (Exit (BitVec 8)) :=
  .request (.inl (.inl (.load (some r)))) fun
    | .ok b => .ret (.done b)
    | .error e => .ret (.fault e)

end Silmaril.Machine.MemInterface.V2.Sail.Alloc.Dialect

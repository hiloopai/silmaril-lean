module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Step.Correspondence.Defs

/-! # Basic commands at an installed Forth engine

The client sees the list machine and a projection of the provider's world.
The Core store also contains private interpreter memory and, in registered
mode, a function table.
-/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Single

open Core Numerics

abbrev exportOf := Session.Engine.exportOf

structure Engine where
  bounds : Bounds
  words : Words.Table
  registered : Bool
  maxPages : Option Nat
  instance_ : ModuleInst
  base : Nat
  ma : Nat

def Engine.bodies (e : Engine) : Module.Bodies :=
  Module.bodies e.bounds e.words e.registered

structure State (W : Type) where
  vm : Machine.State
  pages : Nat
  ready : Bool
  world : W

variable {H W : Type}

def State.config (x : State W) : Machine.Config W := ⟨x.vm, x.pages, x.world⟩

def Engine.initial (e : Engine) (w : W) : State W := ⟨Machine.reset, 1, !e.registered, w⟩

def State.install (x : State W) : State W := { x with ready := true }
/-- A local result retains registration, the provider world, and any previous allocation. -/
def State.afterLocal (x : State W) (r : Machine.State × Status) : State W :=
  { x with vm := r.1, pages := max x.pages (Memory.pagesFor r.1.size) }

def emptyProvider : Machine.Provider Unit Nat := fun _ _ _ _ _ => False

/-- One basic command makes at most one growth request for the private memory.
The nondeterministic profile may refuse it. An oracle overrides this choice. -/
def oracle (P : Profile) (refuse : Bool) : GrowKind → Nat → Nat → Nat → Bool :=
  match P.grow with
  | .nondet => fun _ _ _ _ => refuse
  | .oracle o => o

def Engine.permit (e : Engine) (P : Profile) (pages : Nat) (refuse : Bool) (delta : Nat) : Bool :=
  !(oracle P refuse .memory e.ma pages delta ||
    e.maxPages.any (fun n => decide (n < pages + delta)))

def Engine.env (e : Engine) (P : Profile) (x : State W) (refuse : Bool) : Machine.Env :=
  { arity := Builtin.arity e.words x.ready, need := Machine.space x.pages (e.permit P x.pages refuse) }

/-- The source transition never consults Core memory or the emitted command plan.
Trap and exception outcomes carry the provider's new world. -/
def basic (P : Profile) (e : Engine) (provider : Machine.Provider W Nat) :
    Session.Transition (State W) Step.Basic Result := fun x op y r =>
  ∃ refuse, match op.source e.bounds (e.env P x refuse) x.vm with
    | .inr v => y = x ∧ r = .values [v]
    | .inl a => y.ready = x.ready ∧ ∃ sig, Machine.Handles provider x.config a y.config sig ∧
        Builtin.Source.result sig = r

/-- Invariants at the boundary of each invocation. -/
structure Rep (e : Engine) (view : Store H → W) (inv : Store H → Prop)
    (x : State W) (s : Store H) : Prop where
  resident : Session.Engine.Resident e.instance_ e.words.length e.base e.bodies s
  linked : Builtin.Linked s e.instance_ e.words e.registered x.ready
  mem : e.instance_.mems[0]? = some e.ma
  memory : ∃ mi im, s.mems[e.ma]? = some mi ∧ Step.Resident e.bounds mi im x.vm ∧
    mi.pages = x.pages ∧ mi.type.limits.max.map Fin.val = e.maxPages
  world : view s = x.world
  invariant : inv s

/-- Both argument and result lists cross the ABI in Wasm declaration order. -/
def replyResult : Machine.Reply Nat → Result
  | .values ys => .values (ys.map Val.i32)
  | .trap => .trap
  | .thrown a => .throw a

/-- Obligations concern provider invocations only. They apply at the reserved
store, before the interpreter updates the live stack, including abrupt returns. -/
structure Contract (P : Profile) (host : HostSemantics H) (e : Engine)
    (view : Store H → W) (inv : Store H → Prop) (provider : Machine.Provider W Nat) : Prop where
  memory : ∀ {s} (m : MemInst), inv s → inv (s.setMem e.ma m) ∧ view (s.setMem e.ma m) = view s
  forward : ∀ {s id d a xs w reply}, inv s → e.words[id.toNat]? = some d →
    e.instance_.funcs[id.toNat]? = some a → xs.length = d.sig.inputs →
    provider (view s) id xs w reply →
    ∃ t, Entry.Finishes P host (invoke s a (xs.map Val.i32))
      ⟨t, {}, (replyResult reply).toAdmin⟩ (replyResult reply) ∧ view t = w
  backward : ∀ {s t} {id : Cell} {d a} {xs : List Cell} {r}, inv s → e.words[id.toNat]? = some d →
    e.instance_.funcs[id.toNat]? = some a → xs.length = d.sig.inputs →
    Entry.Finishes P host (invoke s a (xs.map Val.i32)) ⟨t, {}, r.toAdmin⟩ r →
    inv t ∧ Builtin.Invoke.Post e.instance_ s t d.sig r ∧
      ∃ reply, provider (view s) id xs (view t) reply ∧ replyResult reply = r

end Silmaril.Wasm.Execution.ForthEngine.Single

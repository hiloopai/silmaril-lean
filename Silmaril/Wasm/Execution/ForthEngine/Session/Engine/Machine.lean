module

public import Silmaril.Wasm.Execution.ForthEngine.Single.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Client

/-! # List-machine sessions with a stateful provider -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Engine

open Core Numerics
variable {H W : Type}

/-- Fresh addresses come from the store just before allocation. -/
def atLoad (b : Bounds) (ws : Words.Table) (reg : Bool) (pages : Option Nat)
    (s : Store H) (ready : Entry.Ready H) : Single.Engine :=
  ⟨b, ws, reg, pages, ready.instance_, s.funcs.length, s.mems.length⟩

/-- Independent step, client control and registration on the list machine.
Each step uses the current world, readiness and physical page count. -/
def machine (P : Profile) (e : Single.Engine) (provider : Machine.Provider W Nat) :
    Transition (Single.State W) Cmd Reply :=
  command (Single.basic P e provider) (if e.registered then some Single.State.install else none)

/-- The only additional provider obligation for sessions is that writing
the private registration table preserves the provider's state and invariant.
Direct mode has no such write. -/
def Registration (e : Single.Engine) (view : Store H → W) (inv : Store H → Prop) : Prop :=
  e.registered = true → ∀ {s}, inv s →
    inv (Register.installed s e.instance_ e.words.length) ∧
      view (Register.installed s e.instance_ e.words.length) = view s

/-- A single-command boundary together with the optional client entry
and the full set of exported names. -/
structure Rep (e : Single.Engine) (view : Store H → W) (inv : Store H → Prop)
    (x : Single.State W) (s : Store H) : Prop where
  basic : Single.Rep e view inv x s
  names : Names e.instance_
  init : Initializer e.instance_ e.words.length e.base e.registered s

end Silmaril.Wasm.Execution.ForthEngine.Session.Engine

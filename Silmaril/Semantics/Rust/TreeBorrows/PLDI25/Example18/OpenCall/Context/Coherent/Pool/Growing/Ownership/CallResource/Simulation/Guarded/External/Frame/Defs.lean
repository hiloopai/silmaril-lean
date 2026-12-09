module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame

open OpenCall (Program Function)
open Iris Iris.BI

/-- The runtime let-RHS fragment, with frames ordered from inner to outer. -/
structure Let where
  binder : Option String
  tail : Source.Expr

def Let.wrap (f : Let) (thread : Example18.Thread) : Example18.Thread :=
  .inl (.letE f.binder (thread.elim id Result.toExpr) f.tail)

def fillThread : List Let → Example18.Thread → Example18.Thread
  | [], thread => thread
  | f :: fs, thread => fillThread fs (f.wrap thread)

def fillPool (frames : List Let) (slot : Nat) (pool : Example18.Pool) : Example18.Pool :=
  ⟨pool.threads.modify slot (fillThread frames), pool.state⟩

def fillPosition {Phase : Type} (target source : List Let)
    (p : Position Phase) : Position Phase :=
  p.after p.phase (fillPool target p.slot p.target) (fillPool source p.slot p.source)

/-- A running slot contains an actual non-result. A return is represented by
the other thread constructor, which the frame turns into a physical let. -/
def Canonical (pool : Example18.Pool) (slot : Nat) : Prop :=
  ∀ e, pool.threads[slot]? = some (.inl e) → e.toResult = none

variable {GF : BundledGFunctors} {Phase : Type}

/-- Transport the two linear assertions across the code change at the slot.
The witness keeps the original phase and both physical sparse states. -/
structure ResourceFrame (target source : List Let) (world localResources : Assertion GF Phase) : Prop where
  world (p : Position Phase) : world (fillPosition target source p) ⊣⊢ world p
  localResources (p : Position Phase) : localResources (fillPosition target source p) ⊣⊢ localResources p

local bi (IProp GF)

/-- Related physical returns of an unfilled body and the linear resources
that belong to its original selected slot. -/
def BodyReturns (ext : ResultRel GF) (slot : Nat) (localResources : Assertion GF Phase)
    (p : Position Phase) : IProp GF :=
  iprop(∃ rt : Source.Result, ∃ rs : Source.Result,
    ⌜p.slot = slot ∧ p.target.threads[slot]? = some (.inr rt) ∧
      p.source.threads[slot]? = some (.inr rs)⌝ ∗ ext slot rt rs ∗ localResources p)

/-- Match an installed source entry once, then prove its body for every
admitted argument pair at the selected slot. The selected expression is
the applied body. The original pool supplies the other threads and state. -/
def InstalledBody (target source : Program) (world localResources : Assertion GF Phase)
    (ext : ResultRel GF) (name : String) (slot : Nat)
    (admit : Position Phase → Source.Result → Source.Result → Prop) : Prop :=
  ∀ fnS : Function, source name = some fnS →
    ∃ fnT : Function, target name = some fnT ∧
      ∀ p vt vs, p.slot = slot → (p.target.threads[slot]?).isSome = true →
        (p.source.threads[slot]?).isSome = true → admit p vt vs →
        ext slot vt vs ⊢ Sim (Activation.Step target) (Activation.Step source) world localResources
          (BodyReturns ext slot localResources) (replaceCode p (fnT.apply vt) (fnS.apply vs))

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame

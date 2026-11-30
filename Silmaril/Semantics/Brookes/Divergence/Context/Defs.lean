module

public import Silmaril.Semantics.Brookes.Divergence.Defs

/-! # Observations in shared-store parallel contexts -/

@[expose] public section

namespace Silmaril.Semantics.Brookes.Divergence

universe u v x

/-- A single hole surrounded by any finite nesting of parallel nodes. Each
sibling is a machine with a fixed entry control on the same store type. The
indices record the hole result and the ordered product result of the context. -/
inductive ParallelContext (Store : Type u) : Type v → Type v → Type (max u (v + 1) (x + 1)) where
  | hole {A : Type v} : ParallelContext Store A A
  | parLeft {A B C : Type v} {Y : Type x} (peer : Machine Store Y B) (entry : Y)
      (outer : ParallelContext Store (A × B) C) : ParallelContext Store A C
  | parRight {A B C : Type v} {Y : Type x} (peer : Machine Store Y B) (entry : Y)
      (outer : ParallelContext Store (B × A) C) : ParallelContext Store A C

namespace ParallelContext

variable {Store : Type u}

/-- Products of the hole control and the sibling controls, in scheduler order. -/
def Control : {A B : Type v} → ParallelContext.{u, v, x} Store A B → Type x → Type x
  | _, _, .hole, X => X
  | _, _, .parLeft (Y := Y) _ _ outer, X => outer.Control (X × Y)
  | _, _, .parRight (Y := Y) _ _ outer, X => outer.Control (Y × X)
termination_by structural _ _ ctx _ => ctx

/-- Use the existing unfair shared-store scheduler at every parallel node. -/
def plug : {A B : Type v} → {X : Type x} → (ctx : ParallelContext.{u, v, x} Store A B) →
    Machine Store X A → Machine Store (ctx.Control X) B
  | _, _, _, .hole, machine => machine
  | _, _, _, .parLeft peer _ outer, machine => outer.plug (machine.parallel peer)
  | _, _, _, .parRight peer _ outer, machine => outer.plug (peer.parallel machine)
termination_by structural _ _ _ ctx _ => ctx

/-- Pair the hole's entry with each fixed sibling entry in scheduler order. -/
def start : {A B : Type v} → {X : Type x} → (ctx : ParallelContext.{u, v, x} Store A B) →
    X → ctx.Control X
  | _, _, _, .hole, entry => entry
  | _, _, _, .parLeft _ y outer, entry => outer.start (entry, y)
  | _, _, _, .parRight _ y outer, entry => outer.start (y, entry)
termination_by structural _ _ _ ctx _ => ctx

end ParallelContext

variable {Store : Type u} {A : Type v} {X Y : Type x}

/-- Compare finite completed words, productive prefix families and visible
prefixes with a silent tail after plugging into every parallel context. The
productive and silent observations quantify over all initial stores. -/
def Machine.ParallelRefines (p : Machine Store X A) (entry : X)
    (q : Machine Store Y A) (other : Y) : Prop :=
  ∀ {B : Type v} (ctx : ParallelContext.{u, v, x} Store A B),
    (ctx.plug p).ObservationsLE (ctx.start entry) (ctx.plug q) (ctx.start other)

/-- The two machines have the same observations in every parallel context. -/
def Machine.ParallelEquivalent (p : Machine Store X A) (entry : X)
    (q : Machine Store Y A) (other : Y) : Prop :=
  p.ParallelRefines entry q other ∧ q.ParallelRefines other p entry

end Silmaril.Semantics.Brookes.Divergence

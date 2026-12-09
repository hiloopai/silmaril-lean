module

public import Silmaril.Semantics.MaurerSemantics.Defs
public import Silmaril.Semantics.MaurerUB.Defs
public import Silmaril.Semantics.Operational.Projection.Defs

/-! Maps of word configurations and optional instrumentation of named
machines. The reply log is auxiliary state and never controls a step. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerSemantics

/-- Change the instruction alphabet and transport the current state. -/
def mapConfig {α β σ τ : Type*} (f : σ → τ) (g : α → β) (c : Config α σ) : Config β τ :=
  (c.1.map g, f c.2)

variable (H : MaurerUB.Machine)

/-- Keep the post-state and append its Boolean reply on each successful step.
An undefined step has no successor, even if the log is already nonempty. -/
noncomputable def withReplies : MaurerWP.Model H.A (H.State × List Bool) :=
  fun a x => (H.step a x.1).map fun t => (t, x.2 ++ [H.read a t])

/-- Executable version when base equality is decidable. -/
def withRepliesDecide [DecidableEq H.computer.B] : MaurerWP.Model H.A (H.State × List Bool) :=
  fun a x => (H.step a x.1).map fun t => (t, x.2 ++ [decide (t.val (H.cell a) = H.encode true)])

/-- Instrument a total machine, keeping its original action and state types. -/
noncomputable def totalReplies (T : MaurerMachine.Machine) :
    MaurerWP.Model T.A (T.State × List Bool) := withReplies (MaurerUB.Machine.total T)

end Silmaril.Semantics.MaurerSemantics

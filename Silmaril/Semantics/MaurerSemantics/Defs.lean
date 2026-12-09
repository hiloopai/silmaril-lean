module

public import Silmaril.Semantics.MaurerWP.Defs
public import Silmaril.Semantics.Operational.Execution
public import Silmaril.Semantics.Operational.Program.Defs
public import Silmaril.Semantics.SOS.Defs
public import Silmaril.Semantics.Relational.UB.WP.Defs

/-! Small steps and positive big-step rules for finite Maurer words.
Both presentations use only the primitive partial step. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerSemantics

open MaurerWP
universe u v
variable {α : Type u} {σ : Type v}

/-- The remaining instructions and the current state. Also the input to a run. -/
abbrev Config (α : Type u) (σ : Type v) := List α × σ

/-- A transition consumes precisely its label. Undefined steps have no successor. -/
def lts (m : Model α σ) : Cslib.LTS (Config α σ) α where
  Tr c a d := c.1 = a :: d.1 ∧ m a c.2 = some d.2

/-- At most one successor, even for an infinite instruction alphabet. -/
def next (m : Model α σ) : Config α σ → List (α × Config α σ)
  | ([], _) => []
  | (a :: w, s) => ((m a s).map fun t => (a, (w, t))).toList

/-- Only the empty word returns. UB is classified at the first undefined
instruction, before consuming it. No trap or failure value is emitted. -/
def smallStep (m : Model α σ) : Operational.WithUB (Config α σ) σ where
  step := (lts m).UnlabelledTr
  observe c o := c.1 = [] ∧ o = .returned c.2
  ub c := ∃ a w, c.1 = a :: w ∧ m a c.2 = none

/-- A word with its input state has exactly one entry configuration. -/
def program (m : Model α σ) : Operational.HasOpSem (Config α σ) (Config α σ) σ :=
  ⟨Eq, smallStep m⟩

/-- Ground judgments pair an input with a final state or explicit UB. -/
abbrev Judgment (α : Type u) (σ : Type v) := Config α σ × Option σ

/-- Ground instances of the empty-word, undefined-head and defined-head rules.
The last rule propagates either kind of tail result. -/
inductive Rules (m : Model α σ) : SOS.Rule (Judgment α σ) → Prop where
  | done (s : σ) : Rules m ⟨[], (([], s), some s)⟩
  | undefined (a : α) (w : List α) (s : σ) (h : m a s = none) :
      Rules m ⟨[], ((a :: w, s), none)⟩
  | step (a : α) (w : List α) (s t : σ) (r : Option σ) (h : m a s = some t) :
      Rules m ⟨[((w, t), r)], ((a :: w, s), r)⟩

/-- The presentation consumed by the library SOS closure. -/
def rules (m : Model α σ) : Set (SOS.Rule (Judgment α σ)) := {r | Rules m r}

open Silmaril.Relational.UB

/-- Embed a deterministic result in the powerset with catastrophic UB. -/
def result : Option σ → Catastrophic σ
  | some t => Catastrophic.pure t
  | none => ⊤

/-- Interpret the word compositionally using the library's catastrophic bind. -/
noncomputable def denote (m : Model α σ) : List α → σ → Catastrophic σ
  | [], s => Catastrophic.pure s
  | a :: w, s => Catastrophic.bind (result (m a s)) (denote m w)

end Silmaril.Semantics.MaurerSemantics

module

public import Silmaril.SSA.AlgebraicSimulation.Translation
public import Silmaril.SSA.ControlFlow.Thms
public import Silmaril.Logic.Institution.Basic
public import Mathlib.CategoryTheory.Discrete.Basic

/-! Algebraic simulation of independently selected SSA control-flow regions.
Uses Silmaril's block-boundary driver and typed jumps. See the SSA of
Neel Krishnaswami and the attribution in NOTICES/KrishnaswamiSSA. -/

@[expose] public section
namespace Silmaril.SSA.AlgebraicSimulation

variable {S T : Signature} {I O W E A B L : Type}

/-- Total deterministic block transitions. The two sides may have
different live state types. -/
structure Machine (A E O : Type) where
  next : A → List E × (A ⊕ O)

abbrev State (A E O : Type) := (A × List E) ⊕ (O × List E)

def trace : State A E O → List E
  | .inl p => p.2
  | .inr p => p.2

namespace Machine

/-- Exits are absorbing for bounded observation only. The SSA driver
has no outgoing step at a boundary. -/
def tick (d : Machine A E O) : State A E O → State A E O
  | .inl (a, log) =>
    let (es, dest) := d.next a
    dest.map (fun b => (b, log ++ es)) (fun o => (o, log ++ es))
  | .inr z => .inr z

def advance (d : Machine A E O) : Nat → State A E O → State A E O
  | 0, s => s
  | n + 1, s => d.advance n (d.tick s)

/-- The SSA driver carries the ordered history in the packet. Its own
edge alphabet is empty. The boundary packet includes the full trace. -/
def driver (d : Machine A E O) (label : A → L) :
    ControlFlow.Driver (A × List E) (O × List E) L Unit where
  label p := label p.1
  exit _ := ()
  next p := some (d.tick (.inl p))

end Machine

/-- Finite event prefixes are observable even when there is no exit. -/
inductive Observation (E O : Type)
  | events : List E → Observation E O
  | exit : O × List E → Observation E O

def Observation.at (q : Observation E O) (s : State A E O) : Prop :=
  match q with
  | .events es => es <+: trace s
  | .exit z => s = .inr z

def Machine.observes (d : Machine A E O) (s : State A E O) (q : Observation E O) : Prop :=
  ∃ n, q.at (d.advance n s)

/-- Observational simulation with reflection. Step counts are hidden. -/
def Simulates (d : Machine A E O) (e : Machine B E O)
    (s : State A E O) (t : State B E O) : Prop :=
  ∀ q, d.observes s q ↔ e.observes t q

/-- Synchronize the visible history at cutpoints and distinguish live
packets from completed observations. -/
def Related (R : A → B → Prop) : State A E O → State B E O → Prop
  | .inl (a, es), .inl (b, fs) => R a b ∧ es = fs
  | .inr z, .inr y => z = y
  | _, _ => False

def height (rank : A → Nat) : State A E O → Nat
  | .inl p => rank p.1
  | .inr _ => 0

/-- One source edge is matched by finitely many target edges. A zero
match must keep the visible history and decrease the source rank. -/
def Certificate (d : Machine A E O) (e : Machine B E O)
    (R : A → B → Prop) (rank : A → Nat) : Prop :=
  ∀ a b, R a b → ∀ log, ∃ k,
    Related R (d.tick (.inl (a, log))) (e.advance k (.inl (b, log))) ∧
    (0 < k ∨ height rank (d.tick (.inl (a, log))) < rank a)

/-- A selected region owns its live labels, typed block arguments and raw
boundary. Its exit projection can retain the final world and exit tag. -/
structure CFG (S : Signature) (I W O : Type) where
  Label : Type
  Packet : Label → Type
  Boundary : Type
  enter : I → ControlFlow.Jump Packet
  block : ControlFlow.Jump Packet →
    Code S.pure S.ordered (ControlFlow.Jump Packet ⊕ Boundary)
  observe : Boundary → W → O

namespace CFG

abbrev Live (g : CFG S I W O) := ControlFlow.Jump g.Packet × W

def machine (g : CFG S I W O) (M : Model S W E) : Machine g.Live E O where
  next s :=
    let (dest, w, es) := (g.block s.1).eval M.pure M.ordered s.2
    (es, dest.map (fun j => (j, w)) (fun b => g.observe b w))

def start (g : CFG S I W O) (i : I) (w : W) : State g.Live E O :=
  .inl ((g.enter i, w), [])

def driver (g : CFG S I W O) (M : Model S W E) :=
  (g.machine M).driver (fun a => a.1.1)

def map (f : SigMap S T) (g : CFG S I W O) : CFG T I W O :=
  ⟨g.Label, g.Packet, g.Boundary, g.enter, fun j => (g.block j).map f.pure f.ordered, g.observe⟩

/-- Replace the bodies while retaining the typed interface of every edge. -/
def withBlock (g : CFG S I W O)
    (body : ControlFlow.Jump g.Packet →
      Code S.pure S.ordered (ControlFlow.Jump g.Packet ⊕ g.Boundary)) : CFG S I W O :=
  { g with block := body }

/-- A single pure evaluation, projecting just the result. -/

def returnTerm (e : Term S.pure I O) : CFG S I W O where
  Label := Unit
  Packet _ := I
  Boundary := O
  enter i := ⟨(), i⟩
  block j := .compute e j.2 fun y => .done (.inr y)
  observe y _ := y

end CFG

/-- The shared input can contain distinct source and target inputs.
The guard restricts the input and initial world, never the execution. -/
structure Sentence (S : Signature) (I W O : Type) where
  guard : I → W → Prop
  source : CFG S I W O
  target : CFG S I W O

def Sentence.map (f : SigMap S T) (s : Sentence S I W O) : Sentence T I W O :=
  ⟨s.guard, s.source.map f, s.target.map f⟩

def Holds (M : Model S W E) (s : Sentence S I W O) : Prop :=
  ∀ i w, s.guard i w → Simulates (s.source.machine M) (s.target.machine M)
    (s.source.start i w) (s.target.start i w)

end Silmaril.SSA.AlgebraicSimulation

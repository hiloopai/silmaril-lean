module

public import Silmaril.Semantics.Continuation.Thms
public import Silmaril.Formats.Sqlite.Vdbe.Boundary.Defs
import Silmaril.Proofs.Formats.Sqlite.Vdbe.Boundary

public section

namespace Silmaril.Formats.Sqlite.Vdbe.Boundary

variable {db : Database} {p : Program} {s t u : State} {e f : Event}

theorem next_trace (h : Next db p s e t) : Trace db p s t :=
  Proofs.Formats.Sqlite.Vdbe.Boundary.next_trace h

/-- Erase the delimiters to recover a single instruction trace. -/
theorem walk_trace {es : List Event} (h : Walk (Next db p) s es t) : Trace db p s t :=
  Proofs.Formats.Sqlite.Vdbe.Boundary.walk_trace h

theorem next_unique (h : Next db p s e t) (k : Next db p s f u) : e = f ∧ t = u :=
  Proofs.Formats.Sqlite.Vdbe.Boundary.next_unique h k

theorem next_effect (h : Next db p s e t) :
    match e with
    | .row vs => t.rows = s.rows ++ [vs] ∧ t.halted = none
    | .halt code => t.rows = s.rows ∧ t.halted = some code :=
  Proofs.Formats.Sqlite.Vdbe.Boundary.next_effect h

variable {L N S : Type} {plan : L → Option (Event × L)} {native : N → Option (Event × N)}
  {saved : L → N → Prop} {vdbe : L → State → Prop} {n : N}

/-- A common label guarantees progress on both machines up to the next boundary. -/
theorem resume (sim : Simulation db p native plan saved vdbe)
    (h : Related saved vdbe n s) (active : s.halted = none) :
    ∃ e n' s', Edge native n e n' ∧ Next db p s e s' ∧ Related saved vdbe n' s' :=
  Proofs.Formats.Sqlite.Vdbe.Boundary.resume sim h active

/-- Determinism rules out disagreement for any pair of returned successors. -/
theorem agree (sim : Simulation db p native plan saved vdbe)
    (h : Related saved vdbe n s) (active : s.halted = none)
    {n' : N} (hn : Edge native n e n') (hs : Next db p s f t) :
    e = f ∧ Related saved vdbe n' t :=
  Proofs.Formats.Sqlite.Vdbe.Boundary.agree sim h active hn hs

theorem from_native (sim : Simulation db p native plan saved vdbe)
    (h : Related saved vdbe n s) (active : s.halted = none)
    {es : List Event} {n' : N} (walk : Walk (Edge native) n es n') :
    ∃ t, Walk (Next db p) s es t ∧ Related saved vdbe n' t :=
  Proofs.Formats.Sqlite.Vdbe.Boundary.from_native sim h active walk

theorem from_vdbe (sim : Simulation db p native plan saved vdbe)
    (h : Related saved vdbe n s) (active : s.halted = none)
    {es : List Event} (walk : Walk (Next db p) s es t) :
    ∃ n', Walk (Edge native) n es n' ∧ Related saved vdbe n' t :=
  Proofs.Formats.Sqlite.Vdbe.Boundary.from_vdbe sim h active walk

/-- Execute any finite plan path using only the local implementation obligation. -/
theorem lift_walk {inv : L → S → Prop} {next : S → Event → S → Prop}
    (impl : Implements plan inv next) {l l' : L} {es : List Event}
    (walk : Walk (Edge plan) l es l') {x : S} (hx : inv l x) :
    ∃ y, Walk next x es y ∧ inv l' y :=
  Proofs.Formats.Sqlite.Vdbe.Boundary.lift_walk impl walk hx

open Silmaril.Semantics.Continuation

variable {left : L → N → Prop} {right : L → S → Prop}
  {m : N → Event → N → Prop} {v : S → Event → S → Prop}
  {post : N → S → Prop} {l l' : L}

/-- Prepend the same row on both machines, keeping the continuation’s endpoints. -/
theorem joint_row {vs : List Value} {es : List Event}
    (ml : Implements plan left m) (vr : Implements plan right v)
    (edge : Edge plan l (.row vs) l') :
    Triple (jointWalk m v post) (jointPhase left right l (.row vs :: es))
      (jointPhase left right l' es) :=
  Proofs.Formats.Sqlite.Vdbe.Boundary.joint_row ml vr edge

/-- Halt consumes the entire remaining trace. The empty walks fix both endpoints. -/
theorem joint_halt {code : Nat}
    (ml : Implements plan left m) (vr : Implements plan right v)
    (edge : Edge plan l (.halt code) l') :
    Triple (jointWalk m v post) (jointPhase left right l [.halt code])
      (jointPhase left right l' []) :=
  Proofs.Formats.Sqlite.Vdbe.Boundary.joint_halt ml vr edge

end Silmaril.Formats.Sqlite.Vdbe.Boundary

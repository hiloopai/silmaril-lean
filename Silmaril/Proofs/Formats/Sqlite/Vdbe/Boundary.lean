module

public import Silmaril.Semantics.Continuation.Defs
public import Silmaril.Formats.Sqlite.Vdbe.Boundary.Defs
import Silmaril.Formats.Sqlite.Vdbe.Thms
import Silmaril.Proofs.Formats.Sqlite.Vdbe

public section

namespace Silmaril.Proofs.Formats.Sqlite.Vdbe.Boundary

open Silmaril.Formats.Sqlite.Vdbe Silmaril.Formats.Sqlite.Vdbe.Boundary

variable {db : Database} {p : Program} {s t u : State} {e f : Event}

theorem next_trace (h : Next db p s e t) : Trace db p s t := by
  induction h with
  | emit step _ => exact .cons (step_iff.mp step) (.refl _)
  | silent step _ _ ih => exact .cons (step_iff.mp step) ih

theorem walk_trace {es : List Event} (h : Walk (Next db p) s es t) : Trace db p s t := by
  induction h with
  | nil => exact .refl _
  | row edge _ ih => exact Trace.trans (next_trace edge) ih
  | halt edge => exact next_trace edge

theorem next_unique (h : Next db p s e t) (k : Next db p s f u) : e = f ∧ t = u := by
  induction h generalizing f u with
  | emit st ev =>
    cases k with
    | emit st' ev' => exact ⟨Option.some.inj (ev.symm.trans ev'), Except.ok.inj (st.symm.trans st')⟩
    | silent _ ev' _ => simp [ev] at ev'
  | silent st ev _ ih =>
    cases k with
    | emit _ ev' => simp [ev] at ev'
    | silent st' _ tail =>
      cases Except.ok.inj (st.symm.trans st')
      exact ih tail

private theorem copy_effect (s : State) (n i j : Nat) :
    (s.copyRegisters n i j).rows = s.rows ∧ (s.copyRegisters n i j).halted = s.halted := by
  induction n generalizing i j s with
  | zero => exact ⟨rfl, rfl⟩
  | succ _ ih => exact ih (s.write j (s.registers i)) _ _

theorem next_effect (h : Next db p s e t) :
    match e with
    | .row vs => t.rows = s.rows ++ [vs] ∧ t.halted = none
    | .halt code => t.rows = s.rows ∧ t.halted = some code := by
  induction h with
  | emit st ev =>
    obtain ⟨active, fetch, instr⟩ := step_iff.mp st
    simp only [event, fetch] at ev
    cases instr <;> cases ev
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, active⟩
  | @silent s t _ e st ev _ ih =>
    have same : t.rows = s.rows := by
      obtain ⟨_, fetch, instr⟩ := step_iff.mp st
      simp only [event, fetch] at ev
      cases instr <;> first | rfl | contradiction | exact (copy_effect _ _ _ _).1
    cases e <;> simpa only [same] using ih

variable {L N S : Type} {plan : L → Option (Event × L)} {native : N → Option (Event × N)}
  {saved : L → N → Prop} {vdbe : L → State → Prop} {n : N}

theorem resume (sim : Simulation db p native plan saved vdbe)
    (h : Related saved vdbe n s) (active : s.halted = none) :
    ∃ e n' s', Edge native n e n' ∧ Next db p s e s' ∧ Related saved vdbe n' s' := by
  obtain ⟨l, hn, hs⟩ := h
  obtain ⟨⟨e, l'⟩, edge⟩ := Option.isSome_iff_exists.mp (sim.live hs active)
  obtain ⟨n', nEdge, hn'⟩ := sim.machine hn edge
  obtain ⟨s', sEdge, hs'⟩ := sim.abstractStep hs edge
  exact ⟨e, n', s', nEdge, sEdge, l', hn', hs'⟩

theorem agree (sim : Simulation db p native plan saved vdbe)
    (h : Related saved vdbe n s) (active : s.halted = none)
    {n' : N} (hn : Edge native n e n') (hs : Next db p s f t) :
    e = f ∧ Related saved vdbe n' t := by
  obtain ⟨_, _, _, ne, se, related⟩ := resume sim h active
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hn.symm.trans ne))
  obtain ⟨rfl, rfl⟩ := next_unique hs se
  exact ⟨rfl, related⟩

theorem from_native (sim : Simulation db p native plan saved vdbe)
    (h : Related saved vdbe n s) (active : s.halted = none)
    {es : List Event} {n' : N} (walk : Walk (Edge native) n es n') :
    ∃ t, Walk (Next db p) s es t ∧ Related saved vdbe n' t := by
  induction walk generalizing s with
  | nil => exact ⟨_, .nil _, h⟩
  | row edge _ ih =>
    obtain ⟨_, _, _, ne, se, related⟩ := resume sim h active
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ne.symm.trans edge))
    obtain ⟨t, rest, ht⟩ := ih related (next_effect se).2
    exact ⟨t, .row se rest, ht⟩
  | halt edge =>
    obtain ⟨_, _, _, ne, se, related⟩ := resume sim h active
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ne.symm.trans edge))
    exact ⟨_, .halt se, related⟩

theorem from_vdbe (sim : Simulation db p native plan saved vdbe)
    (h : Related saved vdbe n s) (active : s.halted = none)
    {es : List Event} (walk : Walk (Next db p) s es t) :
    ∃ n', Walk (Edge native) n es n' ∧ Related saved vdbe n' t := by
  induction walk generalizing n with
  | nil => exact ⟨_, .nil _, h⟩
  | row edge _ ih =>
    obtain ⟨_, _, _, ne, se, related⟩ := resume sim h active
    obtain ⟨rfl, rfl⟩ := next_unique se edge
    obtain ⟨n', rest, hn⟩ := ih related (next_effect edge).2
    exact ⟨n', .row ne rest, hn⟩
  | halt edge =>
    obtain ⟨_, _, _, ne, se, related⟩ := resume sim h active
    obtain ⟨rfl, rfl⟩ := next_unique se edge
    exact ⟨_, .halt ne, related⟩

theorem lift_walk {inv : L → S → Prop} {next : S → Event → S → Prop}
    (impl : Implements plan inv next) {l l' : L} {es : List Event}
    (walk : Walk (Edge plan) l es l') {x : S} (hx : inv l x) :
    ∃ y, Walk next x es y ∧ inv l' y := by
  induction walk generalizing x with
  | nil => exact ⟨_, .nil _, hx⟩
  | row edge _ ih =>
    obtain ⟨y, first, hy⟩ := impl hx edge
    obtain ⟨z, rest, hz⟩ := ih hy
    exact ⟨z, .row first rest, hz⟩
  | halt edge =>
    obtain ⟨y, last, hy⟩ := impl hx edge
    exact ⟨y, .halt last, hy⟩

open Silmaril.Semantics.Continuation

variable {left : L → N → Prop} {right : L → S → Prop}
  {m : N → Event → N → Prop} {v : S → Event → S → Prop}
  {post : N → S → Prop} {l l' : L}

theorem joint_row {vs : List Silmaril.Formats.Sqlite.Value} {es : List Event}
    (ml : Implements plan left m) (vr : Implements plan right v)
    (edge : Edge plan l (.row vs) l') :
    Triple (jointWalk m v post) (jointPhase left right l (.row vs :: es))
      (jointPhase left right l' es) := by
  rintro ⟨n, x, rest⟩ ⟨hn, hx, rfl⟩ k
  obtain ⟨n', hm, hn'⟩ := ml hn edge
  obtain ⟨x', hv, hx'⟩ := vr hx edge
  obtain ⟨d, t, wm, wv, h⟩ := k (n', x', es) ⟨hn', hx', rfl⟩
  exact ⟨d, t, .row hm wm, .row hv wv, h⟩

theorem joint_halt {code : Nat}
    (ml : Implements plan left m) (vr : Implements plan right v)
    (edge : Edge plan l (.halt code) l') :
    Triple (jointWalk m v post) (jointPhase left right l [.halt code])
      (jointPhase left right l' []) := by
  rintro ⟨n, x, rest⟩ ⟨hn, hx, rfl⟩ k
  obtain ⟨n', hm, hn'⟩ := ml hn edge
  obtain ⟨x', hv, hx'⟩ := vr hx edge
  obtain ⟨d, t, wm, wv, h⟩ := k (n', x', []) ⟨hn', hx', rfl⟩
  cases wm
  cases wv
  exact ⟨_, _, .halt hm, .halt hv, h⟩

end Silmaril.Proofs.Formats.Sqlite.Vdbe.Boundary

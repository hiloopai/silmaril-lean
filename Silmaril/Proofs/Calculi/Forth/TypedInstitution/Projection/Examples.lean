module

public import Silmaril.Calculi.Forth.TypedInstitution.Projection.Examples.Defs

public section
namespace Silmaril.Proofs.Calculi.Forth.TypedInstitution.Projection.Examples

open Silmaril.Calculi.Forth Silmaril.Calculi.Forth.TypedInstitution
open Silmaril.Calculi.Forth.TypedInstitution.Recursive.Examples
open Silmaril.Calculi.Forth.TypedInstitution.Projection.Examples
open Effects

private abbrev U : Institution.Model countdownTarget.sig.alphabet Institution.System.sig :=
  ⟨counter.target.system, counter.names.map⟩

private theorem polled (w : Nat) (r : Reply Bool Nat) :
    (⟨[], w⟩, r) ∈ U.behavior Institution.finite call.code ↔ r = .ok ⟨[true], 0⟩ :=
  Premonoidal.Recursive.Examples.countdown_exec w r

private theorem marked (w : Nat) (r : Reply Bool Nat) :
    (⟨[], w⟩, r) ∈ U.behavior Institution.finite mark.code ↔ r = .ok ⟨[true], w⟩ := by
  have e := mark_iff w r
  rw [Recursive.adequate] at e
  exact ⟨fun hr => e.mp ⟨⟨.nil, trivial⟩, hr⟩, fun eq => (e.mpr eq).2⟩

private theorem hidden (a : Arrow .general countdownTarget.sig [] [()]) (f : Nat → Nat)
    (result : ∀ (w : Nat) (r : Reply Bool Nat), (⟨[], w⟩, r) ∈ U.behavior Institution.finite a.code ↔
      r = .ok ⟨[true], f w⟩) :
    counter.behavior (OpenSystem.stackOnly Unit) a = {([], .ok [true])} := by
  apply Set.ext
  intro out
  constructor
  · rintro ⟨⟨⟨xs, w⟩, r⟩, ⟨⟨fits, _⟩, run⟩, eq⟩
    cases fits
    have hr := (result w _).mp run
    subst r
    exact eq.symm
  · rintro rfl
    exact ⟨(⟨[], (0 : Nat)⟩, .ok ⟨[true], f 0⟩), ⟨⟨.nil, trivial⟩, (result 0 _).mpr rfl⟩, rfl⟩

theorem equal_stacks : counter.Sat (OpenSystem.stackOnly Unit) ⟨_, _, .eq call mark⟩ :=
  (hidden call (fun _ => 0) polled).trans (hidden mark id marked).symm

private theorem flag (w : Nat) (r : Reply Bool Nat) :
    (⟨[true], w⟩, r) ∈ U.behavior Institution.finite inspect.code ↔
      r = .ok ⟨[w != 0, true], w - 1⟩ := by
  have hit : Runs Denotation.Examples.rules (graph (Premonoidal.Recursive.Examples.raw Id))
    2 (.start [.prim ()] [true] w) (.inl (.ok ⟨[w != 0, true], w - 1⟩)) :=
    .step (.primOk rfl) (.halt .done)
  exact ⟨fun ⟨_, hr⟩ => (hr.terminal_unique hit).2, fun eq => eq.symm ▸ ⟨2, hit⟩⟩

theorem after_inspect :
    ¬ counter.Sat (OpenSystem.stackOnly Unit) ⟨_, _, .le (mark.seq inspect) (call.seq inspect)⟩ := by
  have yes : ([], .ok [true, true]) ∈ counter.behavior (OpenSystem.stackOnly Unit) (mark.seq inspect) := by
    refine ⟨(⟨[], (1 : Nat)⟩, .ok ⟨[true, true], (0 : Nat)⟩), ⟨⟨.nil, trivial⟩, ?_⟩, rfl⟩
    exact (U.finite_append mark.code inspect.code _ _).mpr
      (.inl ⟨_, (marked 1 _).mpr rfl, (flag 1 _).mpr rfl⟩)
  intro h
  obtain ⟨⟨⟨xs, w⟩, r⟩, ⟨⟨fits, _⟩, run⟩, eq⟩ := h yes
  cases fits
  rcases (U.finite_append call.code inspect.code _ _).mp run with ⟨st, hc, hi⟩ | ⟨_, _, hc, _⟩
  · have hs := Reply.ok.inj ((polled w _).mp hc)
    subst st
    have hr := (flag 0 _).mp hi
    subst r
    cases eq
  · cases (polled w _).mp hc

end Silmaril.Proofs.Calculi.Forth.TypedInstitution.Projection.Examples

module

public import Silmaril.Process.LPS.Machines.MaurerPGA.Defs
public import Silmaril.Process.LPS.RunExt
public import Silmaril.Semantics.Maurer.Thms
import Silmaril.Proofs.Process.LPS.Machines.MaurerPGA.Relocation

public section

namespace Silmaril.Proofs.Process.LPS.Machines.MaurerPGA

open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines.MaurerPGA
open Silmaril.Semantics

private theorem prefix_step (op : Maurer.Op Nat Word) (tail : Thread)
    (p : Placement) (s : Logical) :
    step ⟨p, s, cursorEquiv (registerPrefix op tail), none⟩ =
      .ok ⟨⟨p, { s with regs := op s.regs }, cursorEquiv tail, none⟩, []⟩ := by
  unfold step registerPrefix
  rw [logicalStep_vis]
  rfl

private theorem prefix_only (entry : Cursor) (segs : List Segment) (spec : Sys SyscallEffect)
    (refused : RefusalFilter) (p : Placement) (s : Logical) (m : Model)
    (running : m.halted = none) (op : Maurer.Op Nat Word) (tail : Thread) :
    let before : Config (isa entry) := ⟨⟨p, s, cursorEquiv (registerPrefix op tail), none⟩, m⟩
    let after : Config (isa entry) :=
      ⟨⟨p, { s with regs := op s.regs }, cursorEquiv tail, none⟩, m⟩
    SStep segs spec refused before [] (.next after) ∧
      (∀ events target, SStep segs spec refused before events target →
        events = [] ∧ target = .next after) := by
  dsimp only
  have account : accountStep (isa entry) segs ⟨p, s, cursorEquiv (registerPrefix op tail), none⟩ m =
      .ok (⟨p, { s with regs := op s.regs }, cursorEquiv tail, none⟩, m) := by
    simp [accountStep, isa, prefix_step, materializeModelAccesses_nil]
  have pending : (isa entry).svcPending ⟨p, s, cursorEquiv (registerPrefix op tail), none⟩ = none := rfl
  refine ⟨.instr running pending account, ?_⟩
  intro events target h
  cases h <;> simp_all
  cases account
  rfl

private theorem trace_iff_step {machine : UserIsa} {segs : List Segment} {spec : Sys SyscallEffect}
    {refused : RefusalFilter} {start end' : Config machine}
    (step : SStep segs spec refused start [] (.next end'))
    (only : ∀ events target, SStep segs spec refused start events target →
      events = [] ∧ target = .next end') :
    TraceEquiv (ObsTrace segs spec refused start) (ObsTrace segs spec refused end') := by
  intro tr
  constructor
  · rintro ⟨events, final, run, pre⟩
    cases run with
    | refl _ => exact ⟨[], end', .refl _, pre⟩
    | step first rest =>
      obtain ⟨rfl, eq⟩ := only _ _ first
      cases eq
      exact ⟨_, final, rest, pre⟩
  · rintro ⟨events, final, run, pre⟩
    exact ⟨events, final, .step step run, pre⟩

private theorem pair_traces (entry : Cursor) (segs : List Segment) (spec : Sys SyscallEffect)
    (refused : RefusalFilter) (p : Placement) (s : Logical) (m : Model)
    (running : m.halted = none) (first second : Maurer.Op Nat Word) (tail : Thread) :
    TraceEquiv
      (ObsTrace segs spec refused (isa := isa entry)
        ⟨⟨p, s, cursorEquiv (registerPrefix first (registerPrefix second tail)), none⟩, m⟩)
      (ObsTrace segs spec refused (isa := isa entry)
        ⟨⟨p, { s with regs := second (first s.regs) }, cursorEquiv tail, none⟩, m⟩) := by
  obtain ⟨step₁, only₁⟩ := prefix_only entry segs spec refused p s m running first
    (registerPrefix second tail)
  obtain ⟨step₂, only₂⟩ := prefix_only entry segs spec refused p
    { s with regs := first s.regs } m running second tail
  have firstTrace := trace_iff_step step₁ only₁
  exact fun tr => (firstTrace tr).trans (trace_iff_step step₂ only₂ tr)

theorem commute_traces (entry : Cursor) (segs : List Segment) (spec : Sys SyscallEffect)
    (refused : RefusalFilter) (p : Placement) (s : Logical) (m : Model) (tail : Thread)
    (running : m.halted = none) {first second : Maurer.Op Nat Word} {I₁ O₁ I₂ O₂ : Set Nat}
    (h₁ : Maurer.RespectsFootprint first I₁ O₁) (h₂ : Maurer.RespectsFootprint second I₂ O₂)
    (outputs : Disjoint O₁ O₂) (no₁₂ : Disjoint O₁ I₂) (no₂₁ : Disjoint O₂ I₁) :
    TraceEquiv
      (ObsTrace segs spec refused (isa := isa entry)
        ⟨⟨p, s, cursorEquiv (registerPrefix first (registerPrefix second tail)), none⟩, m⟩)
      (ObsTrace segs spec refused (isa := isa entry)
        ⟨⟨p, s, cursorEquiv (registerPrefix second (registerPrefix first tail)), none⟩, m⟩) := by
  have eq := congrFun (Maurer.commute h₁ h₂ outputs no₁₂ no₂₁) s.regs
  change first (second s.regs) = second (first s.regs) at eq
  have reverse := pair_traces entry segs spec refused p s m running second first tail
  rw [eq] at reverse
  exact fun tr => (pair_traces entry segs spec refused p s m running first second tail tr).trans
    (reverse tr).symm

end Silmaril.Proofs.Process.LPS.Machines.MaurerPGA

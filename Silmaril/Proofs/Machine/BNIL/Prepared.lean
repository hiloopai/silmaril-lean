module

public import Silmaril.Machine.BNIL.VeIRSite
public import Silmaril.Proofs.Machine.BNIL.Source

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL VeIR.Plan

/-- The interpreter applies phis on entry to an iteration at index zero.
    Lowering applies them on the incoming edge. The target therefore holds
    `vars`, while the suspended source frame still has `f.vars`. -/
structure Ready (c : Config) (a : Site) (f : Frame) (b : Block)
    (vars : Array (Option UInt64)) : Prop where
  fn : f.func = a.fn c
  found : f.func.blocks.find? (·.label == f.pc) = some b
  pc : f.pc = b.label
  index : f.index ≤ b.body.length
  size : vars.size = f.func.locals
  prepared : (if f.index == 0 then phiValues f b else .ok f.vars) = .ok vars

namespace Ready

variable {c : Config} {a : Site} {f : Frame} {b : Block} {vars : Array (Option UInt64)}

theorem mem (ready : Ready c a f b vars) : b ∈ (a.fn c).blocks := by
  rw [← ready.fn]
  exact Array.mem_of_find?_eq_some ready.found

theorem step (ready : Ready c a f b vars) (p : Program) (layout : MemoryLayout)
    (tag : UInt64) (stack : Stack) (state : State) :
    sourceStep p layout tag f stack state =
      if let some stmt := b.body[f.index]? then
        stepStmt p layout tag {f with vars} stack state stmt
      else stepTerm p {f with vars} stack state b.term := by
  have h := ready.prepared
  cases e : (f.index == 0) with
  | false =>
    simp only [e, Bool.false_eq_true, ite_false, Except.ok.injEq] at h
    subst vars
    simp only [sourceStep, ready.found, e, Bool.false_eq_true, ite_false, pure_bind]
    rfl
  | true =>
    simp only [e, ite_true] at h
    simp only [sourceStep, ready.found, e, ite_true, h, bind, Except.bind]
    rfl

/-- The successor of a statement, including resumption after a call, has
    already passed the block's phi point. -/
theorem next (ready : Ready c a f b vars) {vars' : Array (Option UInt64)}
    (lt : f.index < b.body.length) (size : vars'.size = vars.size) :
    Ready c a {f with index := f.index + 1, vars := vars'} b vars' :=
  ⟨ready.fn, ready.found, ready.pc, lt, size.trans ready.size, by simp⟩

theorem entry {first : Block} (_firstAt : (a.fn c).blocks[0]? = some first)
    (found : (a.fn c).blocks.find? (·.label == first.label) = some first)
    (empty : first.phis = []) (size : vars.size = (a.fn c).locals) :
    Ready c a ⟨a.fn c, first.label, none, 0, vars⟩ first vars := by
  refine ⟨rfl, found, rfl, Nat.zero_le _, size, ?_⟩
  simp only [phiValues, empty, List.forIn_nil, pure_bind]
  rfl

end Ready

end Silmaril.Proofs.Machine.BNIL.Simulation

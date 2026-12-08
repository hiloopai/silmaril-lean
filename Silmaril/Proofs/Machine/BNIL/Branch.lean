module

public import Silmaril.Proofs.Machine.BNIL.Expr
public import Silmaril.Proofs.Machine.BNIL.Flow
public import Silmaril.Proofs.Machine.BNIL.Prepared
public import Silmaril.Proofs.Machine.BNIL.Validation

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL VeIR.Plan

/-- A branch either signals a semantic trap or prepares the selected successor.
    Neither outcome can change the source stack, memory, or trace. -/
def Branches (c : Config) (a : Site) (f : Frame) (b : Block)
    (vars : Array (Option UInt64)) (stack : Stack) (state : State) (h : Heap) : Prop :=
  let run := stepTerm c.p {f with vars} stack state b.term
  let label := a.point f.pc f.index
  (∃ msg, run = .error msg ∧ msg ≠ "instruction budget exhausted" ∧
    Reaches c label h "trap" h 5) ∨
  (∃ f' b' vars' h', run = .ok (.next f' stack state) ∧ Ready c a f' b' vars' ∧
    Locals h' a.base vars' ∧ Unchanged h h' a.base (a.base + 2 * vars.size) ∧
    Reaches c label h (a.point f'.pc f'.index) h' 5)

variable {c : Config} {a : Site} {f : Frame} {b : Block} {vars : Array (Option UInt64)}
  {stack : Stack} {state : State} {h : Heap}

private def jumpFrame (f : Frame) (vars : Array (Option UInt64)) (dst : Nat) : Frame :=
  {f with pc := dst, prev := some f.pc, index := 0, vars}

private theorem edge_sound {dst : Nat} {label : String} (small : c.size < 2^60)
    (cov : Covered c a) (ready : Ready c a f b vars) (loc : Locals h a.base vars)
    (edge : EdgeWF (a.fn c) b.label dst)
    (step : stepTerm c.p {f with vars} stack state b.term =
      .ok (.next (jumpFrame f vars dst) stack state))
    (reach : Reaches c (a.point f.pc f.index) h label h 2)
    (mem : (label, edgeExit c a b.label dst) ∈ graph c) :
    Branches c a f b vars stack state h := by
  obtain ⟨target, found, wf⟩ := edge
  have pc : dst = target.label := by symm; simpa using Array.find?_some found
  have sized := ready.size.trans (congrArg Function.locals ready.fn)
  have prep := copyPhis_sound (size := c.size) (f := jumpFrame f vars dst)
    (block := target) (prev := b.label) (by omega) (by simp only [jumpFrame, sized]; exact cov.bounded)
    loc (congrArg some ready.pc) (by simp only [jumpFrame, sized]; exact wf)
  obtain ⟨updated, out, applied, length, writes, new, same⟩ := prep
  refine Or.inr ⟨jumpFrame f vars dst, target, updated, out, step, ?_, new, same, ?_⟩
  · refine ⟨ready.fn, ?_, pc, Nat.zero_le _, length.trans ready.size, ?_⟩
    · change f.func.blocks.find? (·.label == dst) = _
      rw [ready.fn, found]
    · exact applied
  · refine (reach.trans (reaches_jump mem ?_)).mono (by decide)
    simp only [edgeExit, found, Option.getD_some, Exit.eval, writes]
    rfl

private theorem tested {l yes no : String} {cond : Bit} {value : Bool}
    (mem : (l, Exit.test cond yes no) ∈ graph c) (ok : cond.eval h = .ok (truth value)) :
    Reaches c l h (if value then yes else no) h 1 := by
  refine reaches_jump mem ?_
  rw [Exit.eval, ok]
  cases value <;> rfl

/-- All non-call, non-return terminators. Evaluating the condition precedes
    either edge, so an undefined condition never runs a phi update. -/
theorem branches_sound (small : c.size < 2^60) (cov : Covered c a) (ready : Ready c a f b vars)
    (loc : Locals h a.base vars) (ix : f.index = b.body.length)
    (wf : BlockWF c.p (a.fn c) b)
    (kind : match b.term with | .br _ | .condBr .. | .trap => True | _ => False) :
    Branches c a f b vars stack state h := by
  have mem := term_mem cov ready.mem
  have succ := wf.edges
  have valid := wf.term
  cases term : b.term <;>
    simp only [termGraph, term, Term.successors, TermWF, ← ix] at mem succ valid kind
  case trap =>
    refine Or.inl ⟨"explicit trap", ?_, by decide, ?_⟩
    · rw [term]; rfl
    · rw [ready.pc]
      exact (reaches_jump (mem _ List.mem_cons_self) rfl).mono (by decide)
  case br dst =>
    refine edge_sound small cov ready loc (succ dst List.mem_cons_self) ?_ ?_
      (mem _ List.mem_cons_self)
    · rw [term]; rfl
    · rw [ready.pc]
      exact Reaches.refl.mono (by decide)
  case condBr e yes no =>
    have size := ready.size.trans (congrArg Function.locals ready.fn)
    have fits := cov.bounded
    have bound : a.base + 2 * vars.size ≤ 2^64 := by omega
    have check : e.validate vars.size = .ok () := by rw [size]; exact valid.1
    have hd := defined_eval loc bound e check
    have guard := mem _ List.mem_cons_self
    have testEdge := mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have yesEdge := mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have noEdge := mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
    cases result : eval vars e with
    | error msg =>
      rw [result] at hd
      refine Or.inl ⟨msg, ?_, eval_error_ne_fuel result, ?_⟩
      · simp only [term, stepTerm, result]
        rfl
      · rw [ready.pc]
        exact (tested guard hd).mono (by decide)
    | ok word =>
      rw [result] at hd
      have htest := tested testEdge (test_eval loc bound e check result)
      have first := tested guard hd
      cases bit : (word != 0) with
      | true =>
        rw [bit] at htest
        refine edge_sound small cov ready loc (succ yes List.mem_cons_self) ?_ ?_ yesEdge
        · simp only [term, stepTerm, result, bind, Except.bind, bit, ite_true]
          rfl
        · rw [ready.pc]
          exact first.trans htest
      | false =>
        rw [bit] at htest
        refine edge_sound small cov ready loc (succ no (by simp)) ?_ ?_ noEdge
        · simp only [term, stepTerm, result, bind, Except.bind, bit, Bool.false_eq_true, ite_false]
          rfl
        · rw [ready.pc]
          exact first.trans htest

end Silmaril.Proofs.Machine.BNIL.Simulation

module

public import Silmaril.Machine.BNIL.VeIRFlow
public import Silmaril.Proofs.Machine.BNIL.World
public import Silmaril.Proofs.Machine.BNIL.Source

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation
open Silmaril.Machine.BNIL VeIR.Plan

def guardsEval (h : Heap) : List Bit → Except String Bool
  | [] => .ok true
  | b :: bs => do
    if (← b.eval h) != 0 then guardsEval h bs else return false

def act (size : Nat) (h : Heap) (action : Action) : Except String (String × Heap) := do
  if ← guardsEval h action.guards then
    return (action.dest, ← evalWrites size h h action.writes)
  return ("trap", h)

def KeepsStack (c : Config) (a : Site) (h h' : Heap) : Prop :=
  ∀ i, c.output ≤ i → i < a.base → h' i = h i

/-- Simulation for a non-call statement, including any semantic failure
    before its commit point. -/
def Basic (c : Config) (a : Site) (inv : Invocation) (f : Frame) (stack : Stack)
    (s : State) (h : Heap) (rets : List UInt64) (stmt : Stmt) : Prop :=
  let run := stepStmt c.p c.layout inv.tag f stack s stmt
  let target := act c.size h (stmtAction c a f.pc f.index stmt)
  (∃ msg, run = .error msg ∧ msg ≠ "instruction budget exhausted" ∧ target = .ok ("trap", h)) ∨
  (∃ vars s' h', run = .ok (.next {f with index := f.index + 1, vars} stack s') ∧
    target = .ok (a.point f.pc (f.index+1), h') ∧
    vars.size = f.vars.size ∧ Locals h' a.base vars ∧
    World c h' s' rets ∧ KeepsStack c a h h')

structure Context (c : Config) (a : Site) (inv : Invocation) (f : Frame)
    (s : State) (h : Heap) (rets : List UInt64) : Prop where
  small : c.size < 2^60
  valid : c.layout.valid = true
  calls : c.calls.length < 2^55
  installed : c.calls[a.inv]? = some inv
  lo : c.output ≤ a.base
  fits : a.base + 2 * f.vars.size ≤ c.size
  locals : Locals h a.base f.vars
  world : World c h s rets
  length : rets.length = a.inv

theorem Locals.congr {h h' : Heap} {base : Nat} {vars : Array (Option UInt64)}
    (loc : Locals h base vars)
    (same : ∀ i, base ≤ i → i < base + 2 * vars.size → h' i = h i) :
    Locals h' base vars := by
  intro i hi
  obtain ⟨v, val, flag, agrees⟩ := loc i hi
  exact ⟨v, (same _ (by unfold valSlot; omega) (by unfold valSlot; omega)).trans val,
    (same _ (by unfold initSlot; omega) (by unfold initSlot; omega)).trans flag, agrees⟩

theorem World.congr {c : Config} {h h' : Heap} {s : State} {rets : List UInt64}
    (world : World c h s rets) (len : rets.length ≤ c.calls.length)
    (same : ∀ i, i < c.output → h' i = h i) : World c h' s rets := by
  refine ⟨(same 0 (by unfold Config.output; omega)).trans world.flag, ?_, ?_,
    world.trace.congr (fun i _ hi => same i hi)⟩
  · intro i v hv
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hv
    exact (same _ (by unfold Config.output Config.count Config.byteBase; omega)).trans
      (world.results i v hv)
  · intro i b hb
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hb
    rw [expectedSnapshot_length] at hi
    exact (same _ (by unfold Config.output Config.count; omega)).trans (world.bytes i b hb)

end Silmaril.Proofs.Machine.BNIL.Simulation

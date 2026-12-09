module

public import Silmaril.Machine.BNIL.Ninja.Body
public import Silmaril.Machine.BNIL.Ninja.Phi

@[expose] public section

namespace Silmaril.Machine.BNIL.Ninja

/-- Exported CFG exits. The ABI supplies a frame argument even on a tail transfer.
    Return linkage is external, so RET POP observes just the low 32 bits of RAX. -/
inductive Exit where
  | jump (dst : Nat)
  | branch (cond : Scalar) (yes no : Nat)
  | ret (value : Scalar)
  | retPop (rax : Nat)
  | tail (target : Nat) (args : List Scalar)

structure Basic where
  label : Nat
  phis : List Phi
  body : List Instruction
  exit : Exit

structure Routine where
  params : List Nat
  names : Array String
  blocks : Array Basic

structure Lift where
  functions : Array Routine

structure Cursor where
  fn : Routine
  pc : Nat
  prev : Option Nat
  vars : Vars

inductive Position where
  | active (c : Cursor)
  | done (word : UInt64)

def bindArgs (fn : Routine) (args : List UInt64) : Vars :=
  (fn.params.zip args).foldl (fun a (i, x) => a.set! i (some x))
    (Array.replicate fn.names.size none)

def start (src : Lift) (id : Nat) (args : List UInt64) : Option Cursor := do
  let fn ← src.functions[id]?
  let first ← fn.blocks[0]?
  guard (fn.params.length == args.length)
  return ⟨fn, first.label, none, bindArgs fn args⟩

def depart (src : Lift) (fn : Routine) (pc : Nat) (v : Vars) :
    Exit → Option Position
  | .jump dst => some (.active ⟨fn, dst, some pc, v⟩)
  | .branch cond yes no => do
    let word ← (cond.pureEval v).toOption
    return .active ⟨fn, if word != 0 then yes else no, some pc, v⟩
  | .ret value => do return .done (← (value.pureEval v).toOption)
  | .retPop rax => do return .done (mask 32 (← v[rax]?.join))
  | .tail target args => do
    let words ← (args.mapM (Scalar.pureEval v)).toOption
    return .active (← start src target words)

/-- Finite derivations count source blocks, independently of the number of
    effects introduced by import. Missing operands and malformed linkage are
    outside the relation. A memory fault discards the partial state. -/
inductive Finishes (src : Lift) (l : MemoryLayout) (tag : UInt64) :
    Position → State → Except String (UInt64 × State) → Prop where
  | done {x s} : Finishes src l tag (.done x) s (.ok (x, s))
  | step {c : Cursor} {s b v v' s' next out}
      (found : c.fn.blocks.find? (·.label == c.pc) = some b)
      (joined : merge c.prev c.vars b.phis = .ok v)
      (body : Body l tag v s b.body (.ok (v', s')))
      (exit : depart src c.fn c.pc v' b.exit = some next)
      (rest : Finishes src l tag next s' out) :
      Finishes src l tag (.active c) s out
  | fault {c : Cursor} {s b v msg}
      (found : c.fn.blocks.find? (·.label == c.pc) = some b)
      (joined : merge c.prev c.vars b.phis = .ok v)
      (body : Body l tag v s b.body (.error msg)) :
      Finishes src l tag (.active c) s (.error msg)

/-- Arguments are raw ABI words, including the incoming stack pointer last. -/
def Exec (src : Lift) (l : MemoryLayout) (call : Invocation) (s : State)
    (out : Except String (UInt64 × State)) : Prop :=
  ∃ c, start src call.target call.args = some c ∧ Finishes src l call.tag (.active c) s out

inductive Execs (src : Lift) (l : MemoryLayout) :
    List Invocation → State → Except String RunResult → Prop where
  | nil {s} : Execs src l [] s (.ok ⟨#[], s⟩)
  | cons {call calls s x mid out}
      (head : Exec src l call s (.ok (x, mid))) (tail : Execs src l calls mid out) :
      Execs src l (call :: calls) s (out.map fun r => {r with returns := #[x] ++ r.returns})
  | fault {call calls s msg} (head : Exec src l call s (.error msg)) :
      Execs src l (call :: calls) s (.error msg)

end Silmaril.Machine.BNIL.Ninja

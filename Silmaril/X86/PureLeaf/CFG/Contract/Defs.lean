module

public import Silmaril.X86.PureLeaf.CFG.Defs
public import Silmaril.X86.PureLeaf.Contract.Defs

/-! # Runtime contract for acyclic register-only leaves -/

@[expose] public section

namespace Silmaril.X86.PureLeaf.CFG

def IsReturn : Ext9.Instr → Prop
  | .ext8 (.base .ret) | .new .repRet => True
  | _ => False

/-- Local instruction slices and Open9 steps through the first near RET.
Only the return may issue a data access, the entry slot read. -/
inductive FirstReturn (exit : Word) (slot : Nat) : Nat → MState → MState → Prop where
  | ret {m final : MState} {bytes : List Byte} {len : Nat}
      (fetch : m.memory.fetchBytes m.core.rip.toNat len = some bytes)
      (decode : Open9.decode bytes = some (nearRet, len))
      (accesses : MemEvent.ext9Accesses nearRet m.core len = [⟨.load, slot, 8, false⟩])
      (step : Open9.step m = some final) (returned : final.core.rip = exit) :
      FirstReturn exit slot 0 m final
  | next {n : Nat} {m next final : MState} {i : Ext9.Instr} {bytes : List Byte} {len : Nat}
      (fetch : m.memory.fetchBytes m.core.rip.toNat len = some bytes)
      (decode : Open9.decode bytes = some (i, len))
      (nonreturn : ¬ IsReturn i)
      (accesses : MemEvent.ext9Accesses i m.core len = [])
      (step : Open9.step m = some next)
      (tail : FirstReturn exit slot n next final) : FirstReturn exit slot (n + 1) m final

/-- Every register outside the three writable views is preserved before RET. -/
def Preserved (initial current : State) : Prop :=
  current.fsBase = initial.fsBase ∧
    ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → current.read r = initial.read r

/-- The IR terminates and computes the exact register/flag effects. RET keeps
those effects, pops the stack slot and preserves memory. -/
def Correct (f : FunctionObject) (p : Program) : Prop :=
  ∀ {bias m exit}, EntryMapped f bias m → CallReady m exit →
    ∃ steps result, p.eval m.core = some (steps, result) ∧ Preserved m.core result ∧
      FirstReturn exit (m.core.read .rsp).toNat steps m (finishRegisters m exit result)

/-- The result contract retains the first-return and ABI frame guarantees. -/
def ResultCorrect (f : FunctionObject) (spec : State → BitVec 32) : Prop :=
  ∀ {bias m exit}, EntryMapped f bias m → CallReady m exit →
    ∃ steps result, (result.read .rax).setWidth 32 = spec m.core ∧ Preserved m.core result ∧
      FirstReturn exit (m.core.read .rsp).toNat steps m (finishRegisters m exit result)

end Silmaril.X86.PureLeaf.CFG

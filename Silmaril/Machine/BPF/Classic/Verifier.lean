module

public import Silmaril.Machine.BPF.Classic.VM

/-! Backward analysis of the acyclic classic control-flow graph. A mask records
which scratch words must already be initialized on entry to an instruction. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Classic

abbrev Mask := BitVec 16

def slot (k : Word) : Mask := 1#16 <<< k.toNat

/-- The tail starts at the next instruction. Missing successors reject the
program. RET carries requirements across dead fallthrough to match the Linux
scratch check, which does not reset its initialization mask at RET. -/
def requirements (i : ISA.Classic.Insn) (tail : List Mask) : Option Mask :=
  if validOperands i then
    match i with
    | .retK _ | .retA => some (tail.headD 0)
    | .ja k => tail[k.toNat]?
    | .jump _ _ jt jf => do
      let t ← tail[jt.toNat]?
      let f ← tail[jf.toNat]?
      return t ||| f
    | .loadMem _ k => tail[0]?.map (· ||| slot k)
    | .store _ k => tail[0]?.map (· &&& ~~~(slot k))
    | _ => tail[0]?
  else none

/-- Visit each instruction once, including unreachable instructions. -/
def scan (p : Program) : Nat → List Mask → Option (List Mask)
  | 0, table => some table
  | pc + 1, table => do
    let i ← p[pc]?
    let need ← requirements i table
    scan p pc (need :: table)

/-- On success, return one entry requirement per PC. Entry at 0 may still
require initialized scratch. Only RET can pass with an empty successor table. -/
def analyze (p : Program) : Option (List Mask) :=
  if 0 < p.size ∧ p.size ≤ 4096 then scan p p.size [] else none

/-- The standard entry state provides no initialized scratch words. -/
def verify (p : Program) : Bool :=
  match analyze p with
  | some (need :: _) => need == 0
  | _ => false

def Initialized (mem : Scratch) (need : Mask) : Prop :=
  ∀ k : Word, need.getLsbD k.toNat = true → (mem k).isSome

/-- A state satisfying the scratch precondition at its PC. -/
def Ready (table : List Mask) (s : State) : Prop :=
  ∃ need, table[s.pc]? = some need ∧ Initialized s.mem need

/-- A defined halt or a strict forward step preserving the precondition. -/
def Progress (table : List Mask) (pc : Nat) : Step → Prop
  | .halt _ => True
  | .next t => pc < t.pc ∧ Ready table t
  | .ub _ => False

end Silmaril.Machine.BPF.Classic

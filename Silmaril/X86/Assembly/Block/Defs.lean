module

public import Silmaril.X86.Assembly.Body.Defs
public import Silmaril.X86.CallingConvention

/-!
# Annotated inline-assembly blocks with mechanical clobber checking

`AssemblyBlock source` wraps a `Body.Literal source` (the checked literal from
the `x86body%` notation) with an *annotation layer* that declares how the block
interacts with the register state: which registers are inputs and outputs, which
are clobbered or preserved, and what happens to the arithmetic flags.

## Mechanical checking, not trusted facts

Annotations are validated by `checkAnnotations`, which analyses the
*instruction list* syntactically.  The validator runs at elaboration time (via
`decide +kernel`) and raises a compile-time error if any annotation is
inconsistent.

For the **register-only subset** admitted by `Body.checkProfile`—`movI32`,
`mov .d`, `xor r,r`, and `ret`—the following are mechanically enforced:

* No duplicate variable names or register bindings.
* No `preserved` register that the instructions actually write.
* No `actualClobbers` register missing from the instructions' syntactic write set
  (undeclared clobber) and no `actualClobbers` entry that is not actually written
  (false clobber).
* `actualClobbers ⊆ mayClobber`.
* Declaring an output at `w64` for an instruction that writes only 32 bits
  (EAX vs RAX width confusion: `movI32`/`mov .d` write 32 bits zero-extended).
* A self-XOR (`xor r, r`) requires CF = cleared, OF = cleared, ZF = defined,
  SF = cleared in the flag annotation.
* A `fragment` block must not contain `ret`.
* A `sysvFunction` block must end with `ret`.
* A `sysvFunction` must not declare any SysV callee-saved register as an actual
  clobber.

Overdeclaring `mayClobber` (listing a register that is not written) is *permitted*;
it is a conservative approximation.  Overdeclaring `actualClobbers` is *rejected*.

## Scope

The checked subset is intentionally narrow.  Blocks with memory accesses, stack
operations, calls, jumps, or SSE/AVX instructions are outside the subset and
cause `Body.checkProfile` to fail before the annotation check is reached.  The
`SideEffect` type documents these cases; the validator marks them as
declarative-only and does not enforce them mechanically.

## Composing with existing literals

Any `Body.Literal` produced by `x86body%` can be wrapped in an `AssemblyBlock`
using `AssemblyBlock.ofLiteral`.  The bracket notation `x86block%` is sugar
over `x86body%` + `AssemblyBlock.ofLiteral`.
-/

@[expose] public section

namespace Silmaril.X86.Assembly.Block

open Silmaril.X86 (Reg sysv64)
open Silmaril.X86.Ext (Instr)
open Silmaril.X86.Assembly.Body (Literal)

/-! ### Register widths -/

/-- Declared view width of a register operand, in bits. -/
inductive RegWidth where
  | w8  | w16 | w32 | w64
  deriving DecidableEq, Repr, BEq

def RegWidth.bits : RegWidth → Nat
  | .w8 => 8 | .w16 => 16 | .w32 => 32 | .w64 => 64

/-! ### Flag outcomes -/

/-- What an annotation claims about one flag after the block executes.
`defined` = architecture-defined (some value); `preserved` = unchanged from entry. -/
inductive FlagOutcome where
  | set | cleared | defined | undefined | preserved
  deriving DecidableEq, Repr, BEq

/-- Flag effects for all six arithmetic status flags (CF, PF, AF, ZF, SF, OF).
Default value is `.preserved` for every flag: the block leaves them unchanged. -/
structure FlagEffects where
  carry    : FlagOutcome := .preserved
  parity   : FlagOutcome := .preserved
  adjust   : FlagOutcome := .preserved
  zero     : FlagOutcome := .preserved
  sign     : FlagOutcome := .preserved
  overflow : FlagOutcome := .preserved
  deriving DecidableEq, Repr

/-! ### Variable bindings -/

/-- A named variable bound to a register at a declared width.

For **output** variables the `width` must be consistent with the instruction's
write width: `movI32 rax` writes 32 bits (zero-extends to 64), so the output
must declare `w32`.  Declaring `w64` for such an instruction is rejected. -/
structure VarBinding where
  name  : String
  reg   : Reg
  width : RegWidth
  deriving DecidableEq, Repr

/-- Input/output variable mapping for a block. -/
structure VarMap where
  inputs  : List VarBinding := []
  outputs : List VarBinding := []
  deriving DecidableEq, Repr

def VarMap.allBindings (v : VarMap) : List VarBinding := v.inputs ++ v.outputs
def VarMap.allNames    (v : VarMap) : List String     := v.allBindings.map (·.name)
def VarMap.allRegs     (v : VarMap) : List Reg        := v.allBindings.map (·.reg)

/-! ### Clobber declarations -/

/-- Memory, stack and control side effects.  Declarative only in this version. -/
inductive SideEffect where
  | memRead | memWrite | stackRead | stackWrite | call
  deriving DecidableEq, Repr

/-- Clobber and preservation declarations for a block.

Policy choices:
* Overdeclaring `mayClobber` is *permitted* (a conservative upper bound).
* Overdeclaring `actualClobbers` (claiming a write that did not happen) is *rejected*.
* Underdeclaring `actualClobbers` (omitting a write that happened) is *rejected*,
  *except* for output variable registers, which are implicitly clobbered. -/
structure ClobberDecl where
  /-- Registers the block syntactically writes (minus output variable registers). -/
  actualClobbers : List Reg := []
  /-- Conservative superset; `actualClobbers ⊆ mayClobber` enforced. -/
  mayClobber     : List Reg := []
  /-- Registers the block leaves unchanged; disjoint from `actualClobbers`. -/
  preserved      : List Reg := []
  /-- Flag effects after the block. -/
  flags          : FlagEffects := {}
  /-- Memory/stack/control side effects (declarative; not mechanically checked). -/
  sideEffects    : List SideEffect := []
  deriving DecidableEq, Repr

/-! ### Block kind -/

/-- A `fragment` falls through (no `ret`); a `sysvFunction` ends with `ret`
and observes the System V AMD64 ABI obligations for callee-saved registers. -/
inductive BlockKind where
  | fragment | sysvFunction
  deriving DecidableEq, Repr

/-! ### Syntactic write analysis -/

/-- Registers that an instruction in the **checked subset** syntactically writes.
Outside the subset the list is empty; `checkProfile` has already rejected such
instructions before the annotation check is reached. -/
def instrSyntacticWrites : Instr → List Reg
  | .movI32 dst _               => [dst]
  | .mov .d (.reg dst) _        => [dst]
  | .alu .d .xor (.reg dst) src => if dst == src then [dst] else []
  | _                            => []

/-- Whether an instruction performs only a 32-bit write (zero-extended to 64).
A self-XOR zeroes all 64 bits and is NOT a narrow write; `movI32` and `mov .d`
write only 32 bits (zero-extending). -/
def instrIs32BitWrite : Instr → Bool
  | .movI32 _ _        => true
  | .mov .d (.reg _) _ => true
  | _                  => false

/-- A self-XOR (`xor r, r`) zeroes `r` and sets CF=0, OF=0, ZF=1, SF=0,
PF=defined, AF=undefined. -/
def instrIsSelfXor : Instr → Bool
  | .alu .d .xor (.reg dst) src => dst == src
  | _                             => false

/-- The union of syntactic writes over an instruction list. -/
def bodyWrites (instrs : List Instr) : List Reg :=
  instrs.flatMap instrSyntacticWrites

/-- Flag annotation required by a self-XOR: CF and OF cleared, ZF defined
(it is set to 1, so `defined` or `set` are both acceptable), SF cleared.
AF and PF are architecturally defined but not further specified here. -/
def selfXorFlagsOk (effects : FlagEffects) : Bool :=
  (effects.carry    == .cleared) &&
  (effects.overflow == .cleared) &&
  (effects.zero     == .defined || effects.zero == .set) &&
  (effects.sign     == .cleared)

/-- Check that any self-XOR in the body has consistent flag annotations.
If no self-XOR is present, any flag annotation is acceptable. -/
def checkSelfXorFlagsB (instrs : List Instr) (effects : FlagEffects) : Bool :=
  !instrs.any instrIsSelfXor || selfXorFlagsOk effects

/-! ### Validation errors -/

/-- Errors returned by `checkAnnotations`. -/
inductive ValidationError where
  | duplicateVarName          (n : String) : ValidationError
  | duplicateVarReg           (r : Reg)    : ValidationError
  | outputWidthMismatch       (n : String) : ValidationError
  | actualNotSubsetOfMay      (r : Reg)    : ValidationError
  | preservedClobberConflict  (r : Reg)    : ValidationError
  | undeclaredClobber         (r : Reg)    : ValidationError
  | falseClobber              (r : Reg)    : ValidationError
  | selfXorFlagsMissing                    : ValidationError
  | fragmentContainsRet                    : ValidationError
  | sysvFunctionMissingRet                 : ValidationError
  | sysvCalleeSavedClobbered  (r : Reg)    : ValidationError
  deriving DecidableEq, Repr

/-! ### Annotation validator -/

/-- Elements that appear more than once in `xs` (each returned once).
Uses `Nat.ble 2 (xs.count x)` for a `Bool`-valued ≥ 2 check. -/
private def duplicates {α : Type*} [BEq α] (xs : List α) : List α :=
  xs.eraseDups.filter (fun x => Nat.ble 2 (xs.count x))

/-- Validate annotations against the instruction list.
Returns `[]` if everything is consistent; a non-empty list of errors otherwise. -/
def checkAnnotations
    (instrs : List Instr) (kind : BlockKind)
    (vars : VarMap) (cl : ClobberDecl) : List ValidationError :=
  let errors : List ValidationError := []
  -- 1. Duplicate variable names
  let errors := errors ++ (duplicates vars.allNames).map ValidationError.duplicateVarName
  -- 2. Duplicate register bindings
  let errors := errors ++ (duplicates vars.allRegs).map ValidationError.duplicateVarReg
  -- 3. Output width mismatch: declaring w64 for a 32-bit-write instruction
  let outputRegs := vars.outputs.map (·.reg)
  let badWidths := vars.outputs.filter fun vb =>
    vb.width == .w64 &&
    instrs.any (fun i => instrSyntacticWrites i == [vb.reg] && instrIs32BitWrite i)
  let errors := errors ++ badWidths.map (fun vb => ValidationError.outputWidthMismatch vb.name)
  -- 4. actualClobbers ⊆ mayClobber
  let notInMay := cl.actualClobbers.filter (fun r => !cl.mayClobber.contains r)
  let errors := errors ++ notInMay.map ValidationError.actualNotSubsetOfMay
  -- 5. preserved ∩ actualClobbers = ∅
  let conflict := cl.preserved.filter (fun r => cl.actualClobbers.contains r)
  let errors := errors ++ conflict.map ValidationError.preservedClobberConflict
  -- 6. Undeclared clobbers: body writes a reg not in actualClobbers or output registers
  let actualWrites := bodyWrites instrs
  let undeclared := actualWrites.filter (fun r =>
    !cl.actualClobbers.contains r && !outputRegs.contains r) |>.eraseDups
  let errors := errors ++ undeclared.map ValidationError.undeclaredClobber
  -- 7. False clobbers: actualClobbers claims a reg not written (and not an output register)
  let false_ := cl.actualClobbers.filter (fun r =>
    !actualWrites.contains r && !outputRegs.contains r)
  let errors := errors ++ false_.map ValidationError.falseClobber
  -- 8. Self-XOR flag consistency
  let errors := if !checkSelfXorFlagsB instrs cl.flags
    then errors ++ [ValidationError.selfXorFlagsMissing] else errors
  -- 9. Fragment must not contain ret; sysvFunction must contain ret
  let hasRet := instrs.contains .ret
  let errors := match kind with
    | .fragment     => if hasRet  then errors ++ [.fragmentContainsRet]       else errors
    | .sysvFunction => if !hasRet then errors ++ [.sysvFunctionMissingRet]    else errors
  -- 10. SysV callee-saved registers must not be in actualClobbers
  let calleeSaved := sysv64.calleeSaved
  let errors := match kind with
    | .fragment     => errors
    | .sysvFunction =>
      let clobCallee := calleeSaved.filter (fun r => cl.actualClobbers.contains r)
      errors ++ clobCallee.map ValidationError.sysvCalleeSavedClobbered
  errors

/-- A validated annotation: `checkAnnotations` returned no errors.
Proved by `decide +kernel` at elaboration time. -/
def AnnotationsValid
    (instrs : List Instr) (kind : BlockKind)
    (vars : VarMap) (cl : ClobberDecl) : Prop :=
  checkAnnotations instrs kind vars cl = []

instance (instrs : List Instr) (kind : BlockKind) (vars : VarMap) (cl : ClobberDecl) :
    Decidable (AnnotationsValid instrs kind vars cl) :=
  inferInstanceAs (Decidable (_ = []))

/-! ### AssemblyBlock -/

/-- An annotated assembly block: a `Body.Literal` together with mechanically
validated annotations.

`valid` is a syntactic proposition (decidable, proved at elaboration time by
`decide +kernel`).  It is not a semantic claim about machine execution.  See
`Thms.lean` for the corollaries.

An `AssemblyBlock` composes transparently with existing `x86body%` literals: it
wraps, not replaces, the underlying literal. -/
structure AssemblyBlock (source : String) where
  literal  : Literal source
  kind     : BlockKind
  vars     : VarMap
  clobbers : ClobberDecl
  valid    : AnnotationsValid literal.instructions kind vars clobbers

def AssemblyBlock.instructions {source : String} (b : AssemblyBlock source) : List Instr :=
  b.literal.instructions

def AssemblyBlock.bytes {source : String} (b : AssemblyBlock source) : List Byte :=
  b.literal.bytes

/-- The syntactic write set of a validated block. -/
def AssemblyBlock.syntacticWrites {source : String} (b : AssemblyBlock source) : List Reg :=
  bodyWrites b.instructions

/-- Lift an existing `Body.Literal` to an annotated block when the annotations
are verified by the caller. -/
def AssemblyBlock.ofLiteral {source : String}
    (lit      : Literal source)
    (kind     : BlockKind)
    (vars     : VarMap)
    (clobbers : ClobberDecl)
    (valid    : AnnotationsValid lit.instructions kind vars clobbers) :
    AssemblyBlock source :=
  { literal := lit, kind, vars, clobbers, valid }

end Silmaril.X86.Assembly.Block

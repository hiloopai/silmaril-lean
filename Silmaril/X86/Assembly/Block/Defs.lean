module

public import Silmaril.X86.Assembly.Body.Defs
public import Silmaril.X86.CallingConvention

/-!
# Annotated inline-assembly blocks with mechanical clobber checking

`AssemblyBlock source` wraps a `Body.Literal source` (the checked literal from
`x86body%`) with an **annotation layer** that declares how the block interacts
with the register state.

## Scope: syntactic write-set annotation, not semantic model

`checkAnnotations` is a **syntactic** check.  It analyses the instruction list
to determine which registers are written (the syntactic write set), and validates
the declared clobbers/preserves against that write set.

What `checkAnnotations` does **not** check:
- Whether a register is *read* before it is written (input use / liveness).
- Whether the declared outputs are defined after the block (output liveness).
  Input and output `VarBinding`s are **declarations** that name register roles;
  they do not prove liveness.
- The semantics of `ret`: RET pops the return address from RSP (writes RSP,
  reads an 8-byte slot from the stack).  This is modelled by
  `PureLeaf.Correct` / `PureLeaf.CallReady`, not by `checkAnnotations`.
- Full SysV ABI conformance (frame layout, red zone, alignment).
  Proved by `AbiFunction.SysV`.

## Actual vs may clobbers — precise definitions

- **`actualClobbers`**: registers that the instructions **syntactically write**,
  i.e. registers that appear as write destinations in the parsed instruction list.
  For the checked subset, this is determined by `instrSyntacticWrites`.
  *Not the same as "necessarily changes value"*: writing the same value is still
  a write.
- **`mayClobber`**: a declared conservative upper bound.  Overdeclaring is
  permitted (it tightens to `actualClobbers`); underdeclaring is not checked.
- **`preserved`**: registers that the annotation claims are unchanged.  The
  checker enforces `preserved ∩ actualClobbers = ∅`.

## 32-bit write / EAX zero extension

`movI32 rax` and `mov .d (.reg rax) src` write only 32 bits into EAX, with the
upper 32 bits of RAX **zero-extended** (cleared).  Declaring such an output at
`w64` is rejected: the full 64-bit value is deterministic (high bits = 0), but
the annotation should accurately describe the view width the caller uses.  Callers
expecting a full 64-bit quantity from a 32-bit write receive the zero-extended
value and must declare `w32` if they consume the EAX view.

A self-XOR (`xor r, r`) zeroes all 64 bits; its output is correctly declared at
`w64`.

## BlockKind and `ret`

`Body.checkProfile` (the gatekeeper for `x86body%`) requires a terminal `ret`.
Therefore:

* Only `BlockKind.sysvFunction` is reachable via `x86body%`.
* `BlockKind.fragment` is included in the type for future use with a "body-without-ret"
  literal.  Annotating an `x86body%` literal as `fragment` is immediately rejected
  by `checkAnnotations` (check 9: `fragmentContainsRet`).

## Composing with existing literals

Any `Body.Literal` from `x86body%` can be annotated using `AssemblyBlock.ofLiteral`.
The `x86block%` macro is sugar over `x86body%` + `ofLiteral`.
-/

@[expose] public section

namespace Silmaril.X86.Assembly.Block

open Silmaril.X86 (Reg sysv64)
open Silmaril.X86.Assembly.Body (Literal)

/-! ### Register widths -/

/-- Declared view width of a register operand, in bits.
Use `w32` for 32-bit writes (EAX via `movI32`/`mov .d`; zero-extended to 64).
Use `w64` for 64-bit writes (self-XOR zeroes all 64 bits). -/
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
Default: `.preserved` for every flag (the block leaves them unchanged).
AF is typically `undefined` after ALU instructions; declare it explicitly. -/
structure FlagEffects where
  carry    : FlagOutcome := .preserved
  parity   : FlagOutcome := .preserved
  adjust   : FlagOutcome := .preserved
  zero     : FlagOutcome := .preserved
  sign     : FlagOutcome := .preserved
  overflow : FlagOutcome := .preserved
  deriving DecidableEq, Repr

/-! ### Variable bindings (declarations only) -/

/-- A named variable bound to a register at a declared width.

**Input bindings** declare which register holds an argument on entry.
**Output bindings** declare which register holds the return value on exit.

These are **declarations**, not proofs of liveness.  The checker does not verify
that an input is actually read by any instruction, nor that an output register is
defined (written to) before the block exits. -/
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

/-- Memory, stack and control side effects.  Declarative only in this version:
`checkAnnotations` does not enforce them. -/
inductive SideEffect where
  | memRead | memWrite | stackRead | stackWrite | call
  deriving DecidableEq, Repr

/-- Clobber and preservation declarations for a block.

Policy choices:
* Overdeclaring `mayClobber` is *permitted* (conservative upper bound).
* Overdeclaring `actualClobbers` (claiming a write that did not happen) is *rejected*.
* Underdeclaring `actualClobbers` (omitting a write that happened) is *rejected*,
  *except* for output variable registers, which are implicitly clobbered.
* `preserved ∩ actualClobbers = ∅` is *enforced*.
* For SysV functions, callee-saved registers must not appear in `actualClobbers`. -/
structure ClobberDecl where
  /-- Registers the instructions syntactically write (minus output variable registers). -/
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
and observes the System V AMD64 ABI obligations for callee-saved registers.

**Currently**, only `sysvFunction` is reachable via `x86body%`, which requires
a terminal `ret`.  `fragment` is reserved for a future "body-without-ret" literal. -/
inductive BlockKind where
  | fragment | sysvFunction
  deriving DecidableEq, Repr

/-! ### Syntactic write analysis -/

/-- Registers that an instruction in the **checked subset** syntactically writes.
Outside the subset the list is empty; `checkProfile` has already rejected such
instructions. -/
def instrSyntacticWrites : Ext.Instr → List Reg
  | .movI32 dst _               => [dst]
  | .mov .d (.reg dst) _        => [dst]
  | .alu .d .xor (.reg dst) src => if dst == src then [dst] else []
  | _                            => []

/-- Whether an instruction performs only a 32-bit write (zero-extended to 64).
A self-XOR zeroes *all* 64 bits; `movI32` and `mov .d` write only 32 bits. -/
def instrIs32BitWrite : Ext.Instr → Bool
  | .movI32 _ _        => true
  | .mov .d (.reg _) _ => true
  | _                  => false

/-- A self-XOR (`xor r, r`) zeroes `r` completely (all 64 bits). -/
def instrIsSelfXor : Ext.Instr → Bool
  | .alu .d .xor (.reg dst) src => dst == src
  | _                             => false

/-- Union of syntactic writes over an instruction list. -/
def bodyWrites (instrs : List Ext.Instr) : List Reg :=
  instrs.flatMap instrSyntacticWrites

/-- Flag annotation required by a self-XOR: CF and OF cleared, ZF defined
(it is set to 1, so `defined` or `set` are both acceptable), SF cleared.
AF is architecturally undefined after `xor r,r`; declare it `.undefined`. -/
def selfXorFlagsOk (effects : FlagEffects) : Bool :=
  (effects.carry    == .cleared) &&
  (effects.overflow == .cleared) &&
  (effects.zero     == .defined || effects.zero == .set) &&
  (effects.sign     == .cleared)

/-- Check self-XOR flag consistency.  Passes if no self-XOR is present. -/
def checkSelfXorFlagsB (instrs : List Ext.Instr) (effects : FlagEffects) : Bool :=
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

/-! ### Private per-check helpers (exposed for proofs in Thms.lean) -/

/-- Elements that appear more than once (each returned once). -/
def duplicates {α : Type*} [BEq α] (xs : List α) : List α :=
  xs.eraseDups.filter (fun x => Nat.ble 2 (xs.count x))

def checkDupNames (vars : VarMap) : List ValidationError :=
  (duplicates vars.allNames).map .duplicateVarName

def checkDupRegs (vars : VarMap) : List ValidationError :=
  (duplicates vars.allRegs).map .duplicateVarReg

def checkOutputWidths (instrs : List Ext.Instr) (vars : VarMap) : List ValidationError :=
  (vars.outputs.filter fun vb =>
    vb.width == .w64 &&
    instrs.any (fun i => instrSyntacticWrites i == [vb.reg] && instrIs32BitWrite i)).map
    (fun vb => .outputWidthMismatch vb.name)

def checkActualMay (cl : ClobberDecl) : List ValidationError :=
  (cl.actualClobbers.filter (fun r => !cl.mayClobber.contains r)).map .actualNotSubsetOfMay

def checkPreservedConflict (cl : ClobberDecl) : List ValidationError :=
  (cl.preserved.filter (fun r => cl.actualClobbers.contains r)).map .preservedClobberConflict

def checkUndeclaredClobbers
    (instrs : List Ext.Instr) (vars : VarMap) (cl : ClobberDecl) : List ValidationError :=
  let outputRegs := vars.outputs.map (·.reg)
  let actualWrites := bodyWrites instrs
  (actualWrites.filter (fun r =>
    !cl.actualClobbers.contains r && !outputRegs.contains r) |>.eraseDups).map
    .undeclaredClobber

def checkFalseClobbers
    (instrs : List Ext.Instr) (vars : VarMap) (cl : ClobberDecl) : List ValidationError :=
  let outputRegs := vars.outputs.map (·.reg)
  let actualWrites := bodyWrites instrs
  (cl.actualClobbers.filter (fun r =>
    !actualWrites.contains r && !outputRegs.contains r)).map .falseClobber

def checkSelfXorFlagsErrors (instrs : List Ext.Instr) (cl : ClobberDecl) : List ValidationError :=
  if !checkSelfXorFlagsB instrs cl.flags then [.selfXorFlagsMissing] else []

def checkKindRet (kind : BlockKind) (instrs : List Ext.Instr) : List ValidationError :=
  match kind with
  | .fragment     => if  instrs.contains .ret then [.fragmentContainsRet]    else []
  | .sysvFunction => if !instrs.contains .ret then [.sysvFunctionMissingRet] else []

def checkCalleeSaved (kind : BlockKind) (cl : ClobberDecl) : List ValidationError :=
  match kind with
  | .fragment     => []
  | .sysvFunction =>
    (sysv64.calleeSaved.filter (fun r => cl.actualClobbers.contains r)).map
      .sysvCalleeSavedClobbered

/-! ### Annotation validator -/

/-- Validate annotations against the instruction list.
Returns `[]` if everything is consistent; a non-empty error list otherwise.

The result is the concatenation of the ten per-check functions above.
Structural proofs in `Thms.lean` exploit this factored form. -/
def checkAnnotations
    (instrs : List Ext.Instr) (kind : BlockKind)
    (vars : VarMap) (cl : ClobberDecl) : List ValidationError :=
  checkDupNames vars ++
  checkDupRegs vars ++
  checkOutputWidths instrs vars ++
  checkActualMay cl ++
  checkPreservedConflict cl ++
  checkUndeclaredClobbers instrs vars cl ++
  checkFalseClobbers instrs vars cl ++
  checkSelfXorFlagsErrors instrs cl ++
  checkKindRet kind instrs ++
  checkCalleeSaved kind cl

/-- A validated annotation: `checkAnnotations` returned no errors. -/
def AnnotationsValid
    (instrs : List Ext.Instr) (kind : BlockKind)
    (vars : VarMap) (cl : ClobberDecl) : Prop :=
  checkAnnotations instrs kind vars cl = []

instance (instrs : List Ext.Instr) (kind : BlockKind) (vars : VarMap) (cl : ClobberDecl) :
    Decidable (AnnotationsValid instrs kind vars cl) :=
  inferInstanceAs (Decidable (_ = []))

/-! ### AssemblyBlock -/

/-- An annotated assembly block: a `Body.Literal` together with mechanically
validated annotations.

`valid` is a syntactic proposition (decidable, proved at elaboration time by
`decide +kernel`).  It is a **structural** claim, not a semantic one.
See `Thms.lean` for the structural corollaries; see `PureLeaf.check_sound` for
the semantic model connecting a checked literal to actual execution. -/
structure AssemblyBlock (source : String) where
  literal  : Literal source
  kind     : BlockKind
  vars     : VarMap
  clobbers : ClobberDecl
  valid    : AnnotationsValid literal.instructions kind vars clobbers

def AssemblyBlock.instructions {source : String} (b : AssemblyBlock source) : List Ext.Instr :=
  b.literal.instructions

def AssemblyBlock.bytes {source : String} (b : AssemblyBlock source) : List Byte :=
  b.literal.bytes

/-- The syntactic write set of a validated block. -/
def AssemblyBlock.syntacticWrites {source : String} (b : AssemblyBlock source) : List Reg :=
  bodyWrites b.instructions

/-- Lift an existing `Body.Literal` to an annotated block. -/
def AssemblyBlock.ofLiteral {source : String}
    (lit      : Literal source)
    (kind     : BlockKind)
    (vars     : VarMap)
    (clobbers : ClobberDecl)
    (valid    : AnnotationsValid lit.instructions kind vars clobbers) :
    AssemblyBlock source :=
  { literal := lit, kind, vars, clobbers, valid }

end Silmaril.X86.Assembly.Block

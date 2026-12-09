module

public import Silmaril.Wasm.Wax.Syntax.Defs

@[expose] public section

/-! # Wax syntactic sugar and its normal form

Two Wax constructs are defined by the reference implementation and its language guide as
abbreviations of other Wax syntax:

* `while` (`src/lib-wax/ast_utils.ml`, `lower_while`, Wax `v0.3.0`): a `loop` whose body is
  an `if` on the condition that ends with a branch back to the loop; with both a label and
  a continue-expression, the body is wrapped in a block carrying the label, so that a branch
  to it (a `continue`) still runs the step;
* compound assignment (language guide, "Assignment"): `x op= e` is `x = x op e`;
* an explicitly empty block type `()` is an omitted one (`parser.mly`, `blocktype`: an
  absent type defaults to `{params = [||]; results = [||]}`, so upstream's AST cannot tell
  them apart and the typer infers both).

`desugar` rewrites every occurrence, bottom-up, and the lowering elaborates the desugared
module (`Wax.lower = lowerCore ∘ desugarModule`).
-/

namespace Silmaril.Wasm.Wax

/-- The reserved name of the loop label introduced by `while` (not a lexable label). -/
def whileLoopLabel : String := "$loop"

/-- `Ast_utils.lower_while`. -/
def lowerWhile (lbl : Option String) (cond : Instr) (step : Option Instr) (body : List Instr) :
    Instr :=
  match step, lbl with
  | some s, some l =>
    .loop (some whileLoopLabel) none
      [.if_ none none cond [.block (some l) none body, s,
        .br whileLoopLabel none] none]
  | _, _ =>
    let l := lbl.getD whileLoopLabel
    .loop (some l) none
      [.if_ none none cond (body ++ step.toList ++ [.br l none]) none]

/-- The documented meaning of `x op= e`: `x = x op e`. -/
def compoundExpansion (x : String) (op : Binop) (v : Instr) : Instr :=
  .set x none (.binop op (.get x) v)

/-- `()` as a block type is the omitted block type. -/
def normBlockType : Option BlockType → Option BlockType
  | some ⟨[], []⟩ => none
  | t => t

@[simp] theorem normBlockType_none : normBlockType none = none := rfl

mutual
/-- Rewrite every `while` and compound assignment, bottom-up. -/
def desugar : Instr → Instr
  | .block l t b => .block l (normBlockType t) (desugarList b)
  | .loop l t b => .loop l (normBlockType t) (desugarList b)
  | .while_ l c s b => lowerWhile l (desugar c) (desugarOpt s) (desugarList b)
  | .if_ l t c a e => .if_ l (normBlockType t) (desugar c) (desugarList a) (desugarOptList e)
  | .set x none v => .set x none (desugar v)
  | .set x (some op) v => compoundExpansion x op (desugar v)
  | .tee x v => .tee x (desugar v)
  | .call f as => .call (desugar f) (desugarList as)
  | .tailCall f as => .tailCall (desugar f) (desugarList as)
  | .cast v t => .cast (desugar v) t
  | .test v t => .test (desugar v) t
  | .nonNull v => .nonNull (desugar v)
  | .struct t fs => .struct t (desugarFields fs)
  | .structGet v f => .structGet (desugar v) f
  | .structSet v f w => .structSet (desugar v) f (desugar w)
  | .array t i n => .array t (desugar i) (desugar n)
  | .arrayDefault t n => .arrayDefault t (desugar n)
  | .arrayFixed t es => .arrayFixed t (desugarList es)
  | .arrayGet a i => .arrayGet (desugar a) (desugar i)
  | .arraySet a i v => .arraySet (desugar a) (desugar i) (desugar v)
  | .binop op a b => .binop op (desugar a) (desugar b)
  | .unop op a => .unop op (desugar a)
  | .let_ ps i => .let_ ps (desugarOpt i)
  | .br l v => .br l (desugarOpt v)
  | .brIf l c => .brIf l (desugar c)
  | .brTable ls d i => .brTable ls d (desugar i)
  | .brOnNull l v => .brOnNull l (desugar v)
  | .brOnNonNull l v => .brOnNonNull l (desugar v)
  | .brOnCast l t v => .brOnCast l t (desugar v)
  | .brOnCastFail l t v => .brOnCastFail l t (desugar v)
  | .return_ v => .return_ (desugarOpt v)
  | .sequence es => .sequence (desugarList es)
  | .select c a b => .select (desugar c) (desugar a) (desugar b)
  | .unreachable => .unreachable
  | .nop => .nop
  | .hole => .hole
  | .null => .null
  | .get x => .get x
  | .char c => .char c
  | .string t b => .string t b
  | .int s => .int s
  | .float s => .float s
  | .structDefault t => .structDefault t

def desugarList : List Instr → List Instr
  | [] => []
  | i :: is => desugar i :: desugarList is

def desugarOpt : Option Instr → Option Instr
  | none => none
  | some i => some (desugar i)

def desugarOptList : Option (List Instr) → Option (List Instr)
  | none => none
  | some is => some (desugarList is)

def desugarFields : List (String × Option Instr) → List (String × Option Instr)
  | [] => []
  | (x, v) :: fs => (x, desugarOpt v) :: desugarFields fs
end

/-- Desugar every function body and global initializer of a module. -/
def desugarField : Field → Field
  | .func n t s l b a => .func n t s l (desugarList b) a
  | .global n m t i a => .global n m t (desugar i) a
  | f => f

def desugarModule (m : Module) : Module := m.map desugarField

end Silmaril.Wasm.Wax

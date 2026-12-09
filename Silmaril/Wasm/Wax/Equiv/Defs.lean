module

public import Silmaril.Wasm.Wax.Desugar.Defs
public import Mathlib.Logic.Relation

@[expose] public section

/-! # Sugar equivalence of Wax programs

A *syntactic* equivalence, defined independently of the lowering: two programs are
sugar-equivalent when one can be turned into the other by applying the two documented
abbreviations of Wax, in either direction and at any position:

* `while l c : s { b }` ↦ `lowerWhile l c s b` (upstream `Ast_utils.lower_while`);
* `x op= e` ↦ `x = x op e` (language guide, "Assignment");
* a block type `()` ↦ an omitted block type (`parser.mly`, `blocktype`).

`Step` is one rewrite at one position (the rule at the root, or a `Step` inside exactly one
child); `SugarEq` is its equivalence closure. This is neither equality of lowered outputs
(lowering equivalence) nor equality of behaviour (observational equivalence): it relates
only programs that differ by these abbreviations.
-/

namespace Silmaril.Wasm.Wax

mutual
/-- One application of a sugar rule, at the root or inside one child. -/
inductive Step : Instr → Instr → Prop
  | while_ (l : Option String) (c : Instr) (s : Option Instr) (b : List Instr) :
      Step (.while_ l c s b) (lowerWhile l c s b)
  | compound (x : String) (op : Binop) (v : Instr) :
      Step (.set x (some op) v) (compoundExpansion x op v)
  | emptyBlock (l : Option String) (b : List Instr) :
      Step (.block l (some ⟨[], []⟩) b) (.block l none b)
  | emptyLoop (l : Option String) (b : List Instr) :
      Step (.loop l (some ⟨[], []⟩) b) (.loop l none b)
  | emptyIf (l : Option String) (c : Instr) (a : List Instr) (e : Option (List Instr)) :
      Step (.if_ l (some ⟨[], []⟩) c a e) (.if_ l none c a e)
  | block {l t b b'} : Steps b b' → Step (.block l t b) (.block l t b')
  | loop {l t b b'} : Steps b b' → Step (.loop l t b) (.loop l t b')
  | whileCond {l c c' s b} : Step c c' → Step (.while_ l c s b) (.while_ l c' s b)
  | whileStep {l c s s' b} : StepOpt s s' → Step (.while_ l c s b) (.while_ l c s' b)
  | whileBody {l c s b b'} : Steps b b' → Step (.while_ l c s b) (.while_ l c s b')
  | ifCond {l t c c' a e} : Step c c' → Step (.if_ l t c a e) (.if_ l t c' a e)
  | ifThen {l t c a a' e} : Steps a a' → Step (.if_ l t c a e) (.if_ l t c a' e)
  | ifElse {l t c a e e'} : Steps e e' → Step (.if_ l t c a (some e)) (.if_ l t c a (some e'))
  | set {x op v v'} : Step v v' → Step (.set x op v) (.set x op v')
  | tee {x v v'} : Step v v' → Step (.tee x v) (.tee x v')
  | callee {f f' as} : Step f f' → Step (.call f as) (.call f' as)
  | callArgs {f as as'} : Steps as as' → Step (.call f as) (.call f as')
  | tailCallee {f f' as} : Step f f' → Step (.tailCall f as) (.tailCall f' as)
  | tailCallArgs {f as as'} : Steps as as' → Step (.tailCall f as) (.tailCall f as')
  | cast {v v' t} : Step v v' → Step (.cast v t) (.cast v' t)
  | test {v v' t} : Step v v' → Step (.test v t) (.test v' t)
  | nonNull {v v'} : Step v v' → Step (.nonNull v) (.nonNull v')
  | struct {t fs fs'} : StepFields fs fs' → Step (.struct t fs) (.struct t fs')
  | structGet {v v' f} : Step v v' → Step (.structGet v f) (.structGet v' f)
  | structSetL {v v' f w} : Step v v' → Step (.structSet v f w) (.structSet v' f w)
  | structSetR {v f w w'} : Step w w' → Step (.structSet v f w) (.structSet v f w')
  | arrayInit {t i i' n} : Step i i' → Step (.array t i n) (.array t i' n)
  | arrayLen {t i n n'} : Step n n' → Step (.array t i n) (.array t i n')
  | arrayDefault {t n n'} : Step n n' → Step (.arrayDefault t n) (.arrayDefault t n')
  | arrayFixed {t es es'} : Steps es es' → Step (.arrayFixed t es) (.arrayFixed t es')
  | arrayGetA {a a' i} : Step a a' → Step (.arrayGet a i) (.arrayGet a' i)
  | arrayGetI {a i i'} : Step i i' → Step (.arrayGet a i) (.arrayGet a i')
  | arraySetA {a a' i v} : Step a a' → Step (.arraySet a i v) (.arraySet a' i v)
  | arraySetI {a i i' v} : Step i i' → Step (.arraySet a i v) (.arraySet a i' v)
  | arraySetV {a i v v'} : Step v v' → Step (.arraySet a i v) (.arraySet a i v')
  | binopL {op a a' b} : Step a a' → Step (.binop op a b) (.binop op a' b)
  | binopR {op a b b'} : Step b b' → Step (.binop op a b) (.binop op a b')
  | unop {op a a'} : Step a a' → Step (.unop op a) (.unop op a')
  | let_ {ps i i'} : StepOpt i i' → Step (.let_ ps i) (.let_ ps i')
  | br {l v v'} : StepOpt v v' → Step (.br l v) (.br l v')
  | brIf {l c c'} : Step c c' → Step (.brIf l c) (.brIf l c')
  | brTable {ls d i i'} : Step i i' → Step (.brTable ls d i) (.brTable ls d i')
  | brOnNull {l v v'} : Step v v' → Step (.brOnNull l v) (.brOnNull l v')
  | brOnNonNull {l v v'} : Step v v' → Step (.brOnNonNull l v) (.brOnNonNull l v')
  | brOnCast {l t v v'} : Step v v' → Step (.brOnCast l t v) (.brOnCast l t v')
  | brOnCastFail {l t v v'} : Step v v' → Step (.brOnCastFail l t v) (.brOnCastFail l t v')
  | return_ {v v'} : StepOpt v v' → Step (.return_ v) (.return_ v')
  | sequence {es es'} : Steps es es' → Step (.sequence es) (.sequence es')
  | selectC {c c' a b} : Step c c' → Step (.select c a b) (.select c' a b)
  | selectA {c a a' b} : Step a a' → Step (.select c a b) (.select c a' b)
  | selectB {c a b b'} : Step b b' → Step (.select c a b) (.select c a b')

/-- One step in one element of a list. -/
inductive Steps : List Instr → List Instr → Prop
  | head {a a' as} : Step a a' → Steps (a :: as) (a' :: as)
  | tail {a as as'} : Steps as as' → Steps (a :: as) (a :: as')

/-- One step inside an optional child. -/
inductive StepOpt : Option Instr → Option Instr → Prop
  | some {a a'} : Step a a' → StepOpt (some a) (some a')

/-- One step in one struct-literal field. -/
inductive StepFields : List (String × Option Instr) → List (String × Option Instr) → Prop
  | head {x v v' fs} : StepOpt v v' → StepFields ((x, v) :: fs) ((x, v') :: fs)
  | tail {f fs fs'} : StepFields fs fs' → StepFields (f :: fs) (f :: fs')
end

/-- Sugar equivalence of instructions. -/
def SugarEq : Instr → Instr → Prop := Relation.EqvGen Step

/-- One step inside one function body or global initializer of a module. -/
inductive FieldStep : Field → Field → Prop
  | func {n t s l b b' a} : Steps b b' → FieldStep (.func n t s l b a) (.func n t s l b' a)
  | global {n m t i i' a} : Step i i' → FieldStep (.global n m t i a) (.global n m t i' a)

/-- One step in one field of a module. -/
inductive ModuleStep : Module → Module → Prop
  | head {f f' fs} : FieldStep f f' → ModuleStep (f :: fs) (f' :: fs)
  | tail {f fs fs'} : ModuleStep fs fs' → ModuleStep (f :: fs) (f :: fs')

/-- Sugar equivalence of modules. -/
def ModuleSugarEq : Module → Module → Prop := Relation.EqvGen ModuleStep

end Silmaril.Wasm.Wax

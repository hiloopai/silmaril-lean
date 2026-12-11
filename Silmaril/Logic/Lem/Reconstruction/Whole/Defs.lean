module

public import Silmaril.Logic.Lem.Reconstruction.Defs
public import Silmaril.Logic.Lem.Reconstruction.Expression.Profiles

/-! # Original expression sites of a Lem declaration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole
open Core Elaboration

def bodies : Surface.ValueDef → List Surface.Expr
  | .plain _ b | .inline _ b | .transform _ b => [b.body]
  | .recursive _ bs => bs.map (·.body)

/-- Outermost written expression sites of a single atomic declaration.
Indices distinguish repeated occurrences, even at equal spans. Nested
modules are traversed by the layout. An operator token, type or unavailable
signature has no expression operand and still needs a declaration contract. -/
def operands : Surface.DeclNode → List Surface.Expr
  | .value v => bodies v
  | .claim _ _ _ e => [e]
  | .instanceDef _ _ _ _ vs => vs.flatMap bodies
  | .relations _ _ rs => rs.flatMap fun r => r.premise :: r.args
  | .directive (.termRep _ _ _ _ (.replacement e)) => [e]
  | .directive (.termRep _ _ _ _ (.special _ es)) => es
  | .directive (.termRep _ _ _ _ (.operator ..)) | .directive (.termRep _ _ _ _ .undefined)
  | .directive (.compileMessage ..) | .directive (.renameModule ..) | .directive (.rename ..)
  | .directive (.asciiRep ..) | .directive (.typeRep ..) | .directive (.sorts ..)
  | .directive (.flag ..) | .directive (.termination ..) | .directive (.patternMatch ..)
  | .types .. | .spec .. | .moduleDef .. | .moduleAlias .. | .modules ..
  | .backendModules .. | .classDef .. => []

/-- The syntax and preceding globals are fixed by the installation.
Binders, types and extension rules can vary with the admitted instance. -/
structure Context where
  params : List String
  locals : List String
  ctx : Ctx params.length locals.length
  type : Ty params.length
  forms : Expression.Forms params

def Context.Typed (c : Context) (w : World) (ns : Namespace) (e : Surface.ExprNode) : Prop :=
  Expression.Typed (Expression.registered w.lookup) ns c.params c.forms c.locals c.ctx e c.type

abbrev Context.Tree (c : Context) (w : World) (ns : Namespace) (e : Surface.ExprNode) :=
  Expression.Tree w.lookup ns c.params c.forms c.locals c.ctx e c.type

/-- No obligation may be satisfied by omitting all its instances. -/
structure Family where
  Index : Type
  populated : Nonempty Index
  context : Index → Context

def Family.single (c : Context) : Family := ⟨Unit, ⟨()⟩, fun _ => c⟩

def Family.sized {n} (allowed : Numeric.Assignment n → Prop) (existsSize : ∃ ν, allowed ν)
    (context : (ν : Numeric.Assignment n) → allowed ν → Context) : Family :=
  ⟨{ν // allowed ν}, let ⟨ν, h⟩ := existsSize; ⟨⟨ν, h⟩⟩, fun ν => context ν.val ν.property⟩

abbrev Plan (d : Surface.Decl) := Fin (operands d.val).length → Family

/-- A contract must justify the original headers, operand contexts and
full instance domains for this particular transition. This includes
primitive and foreign declarations with no written expression. -/
abbrev Contract :=
  ∀ {w v : World}, Extension w v → Scope → (d : Surface.Decl) → Publication → Plan d → Prop

structure Profile where
  forms : World → Namespace → (ps : List String) → Expression.Forms ps
  install : Contract

def Profile.ordinary : Profile :=
  ⟨fun _ _ ps => Expression.ordinary ps, fun _ _ _ _ _ => False⟩

/-- An explicit choice of one contract, never a mixture of its premises
and the other contract's contexts. -/
def Contract.union (C D : Contract) : Contract := fun f s d p plan => C f s d p plan ∨ D f s d p plan

variable {w v : World} {d : Surface.Decl}

def Plan.Typed (plan : Plan d) (w : World) (s : Scope) : Prop :=
  ∀ i (ν : (plan i).Index), ((plan i).context ν).Typed w s.visible ((operands d.val).get i).val

abbrev Plan.Trees (plan : Plan d) (w : World) (s : Scope) :=
  ∀ i (ν : (plan i).Index), ((plan i).context ν).Tree w s.visible ((operands d.val).get i).val

def Covered (C : Contract) (f : Extension w v) (s : Scope) (d : Surface.Decl) (p : Publication) : Prop :=
  ∃ plan : Plan d, C f s d p plan ∧ plan.Typed w s

structure Installation (C : Contract) (f : Extension w v) (s : Scope) (d : Surface.Decl) (p : Publication) where
  plan : Plan d
  authorized : C f s d p plan
  trees : plan.Trees w s

end Silmaril.Logic.Lem.Reconstruction.Whole

module

public import Silmaril.Logic.Lem.Elaboration.Resolve.Defs

/-! # Ordinary type parameters of an unsigned definition -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration

private theorem locatedSize {α : Type} [SizeOf α] (x : Surface.Located α) :
    sizeOf x = 1 + sizeOf x.span + sizeOf x.val := by cases x; rfl

private theorem prodSize {α β : Type} [SizeOf α] [SizeOf β] (x : α × β) :
    sizeOf x = 1 + sizeOf x.1 + sizeOf x.2 := by cases x; rfl

private theorem bindingSize (x : Surface.Binding Surface.Expr) :
    sizeOf x = 1 + sizeOf x.head + sizeOf x.annotation + sizeOf x.body := by cases x; rfl

/-- Numeric variables are a separate kind of parameter. -/
def typeVars : Surface.TypeNode → List String
  | .var x => [x]
  | .wild | .length _ => []
  | .paren a => typeVars a.val
  | .arrow a b => typeVars a.val ++ typeVars b.val
  | .app _ ts | .backend _ ts | .tuple ts => ts.flatMap fun t => typeVars t.val
decreasing_by
  all_goals try have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  all_goals simp_all [locatedSize] <;> omega

def patternTypeVars : Surface.PatternNode → List String
  | .wild | .add .. | .lit _ => []
  | .alias p _ | .paren p => patternTypeVars p.val
  | .typed p t => patternTypeVars p.val ++ typeVars t.val
  | .cons p q => patternTypeVars p.val ++ patternTypeVars q.val
  | .app _ ps | .vector ps | .vectorConcat ps | .tuple ps | .list ps =>
    ps.flatMap fun p => patternTypeVars p.val
  | .record fs => fs.flatMap fun f => patternTypeVars f.2.val
decreasing_by
  all_goals try have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  all_goals simp_all [prodSize, locatedSize] <;> omega

def bindingTypeVars (b : Surface.Binding Surface.Expr) : List String :=
  let params := match b.head with
    | .value p => patternTypeVars p.val
    | .function _ ps => ps.flatMap fun p => patternTypeVars p.val
  params ++ b.annotation.toList.flatMap (fun t => typeVars t.val)

/-- Scan the original syntax, including child nodes owned by hooks. Value
binders introduce no new type-variable scope inside a definition. -/
def annotationVars : Surface.ExprNode → List String
  | .ident _ | .backend _ | .lengthVar _ | .lit _ => []
  | .paren e | .block e | .field e _ | .access e .. => annotationVars e.val
  | .typed e t => annotationVars e.val ++ typeVars t.val
  | .app a b | .binop a _ b | .cons a b => annotationVars a.val ++ annotationVars b.val
  | .ite a b c => annotationVars a.val ++ annotationVars b.val ++ annotationVars c.val
  | .tuple es | .list es | .set es | .vector es => es.flatMap fun e => annotationVars e.val
  | .lambda ps e => ps.flatMap (fun p => patternTypeVars p.val) ++ annotationVars e.val
  | .letIn b e => bindingTypeVars b ++ annotationVars b.body.val ++ annotationVars e.val
  | .record base fs => (match base with | none => [] | some e => annotationVars e.val) ++
      fs.flatMap fun f => annotationVars f.2.val
  | .cases scrut arms => (match scrut with | none => [] | some e => annotationVars e.val) ++
      arms.flatMap fun arm => patternTypeVars arm.1.val ++ annotationVars arm.2.val
  | .doBlock _ binds e =>
      binds.flatMap (fun b => patternTypeVars b.1.val ++ annotationVars b.2.val) ++ annotationVars e.val
  | .quant _ bs e =>
      bs.flatMap (fun b => match _h : b with
        | .name _ => []
        | .set p d | .list p d => patternTypeVars p.val ++ annotationVars d.val) ++ annotationVars e.val
  | .comprehension _ e bs pred =>
      annotationVars e.val ++ bs.flatMap (fun b => match _h : b with
        | .name _ => []
        | .set p d | .list p d => patternTypeVars p.val ++ annotationVars d.val) ++ annotationVars pred.val
decreasing_by
  all_goals try have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  all_goals simp_all [bindingSize, prodSize, locatedSize] <;> omega

/-- Allocate a single rigid parameter per distinct annotation variable. -/
def annotationParams (e : Surface.ExprNode) : List String := (annotationVars e).eraseDups

/-- Every quantified name comes from this body and every slot occurs
in the exported type. Lowering at this exact signature is required separately. -/
def Annotated (e : Surface.ExprNode) (sig : Signature) : Prop :=
  sig.params = annotationParams e ∧ sig.params.Nodup ∧
    ∀ i : Fin sig.scheme.arity, i.val ∈ (Inference.instantiate (n := 0) sig.scheme 0).vars

end Silmaril.Logic.Lem.Elaboration

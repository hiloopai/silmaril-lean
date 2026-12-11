module

public import Silmaril.Logic.Lem.Elaboration.Shape.Expression

/-! # Joint inference for ordinary annotated and omitted function types -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core Inference

/-- Source types must form before any inferred parameters are introduced.
All parameters, including the fresh suffix, must be observable in an
instance. The original RHS must also lower at this exact signature. -/
structure InferredFormals (w : World) (ns : Namespace) (e : Surface.ExprNode) (sig : Signature) : Prop where
  written : Annotation.Source.node e ≠ []
  function : (Annotation.formals e).1 ≠ []
  formed : ∀ i : Fin (Annotation.Source.node e).length,
    ∃ a, TypeIn ns (annotationParams e) ((Annotation.Source.node e).get i).val a
  names : ∃ n, sig.params = annotationParams e ++ inferredNames n
  used : sig.UsesParams
  grouped : TupleShape.clear sig.result ∨
    ∃ k : Shape.Scheme sig.scheme, Shape.Of w ns sig.params [] Fin.elim0 (.empty _) e k

namespace Annotation

/-- The outer result ascription contributes a constraint. Parentheses
and blocks around it are transparent. Keep the original node for lowering. -/
def resultType : Surface.ExprNode → Surface.ExprNode × Option Surface.Ty
  | .paren ⟨_, e⟩ | .block ⟨_, e⟩ => resultType e
  | .typed e t => (e.val, some t)
  | e => (e, none)

def writtenSlot (ps : List String) (k : Nat) (i : Fin ps.length) :
    Fin (ps ++ inferredNames k).length := ⟨i.val, by simp; omega⟩

def freshSlot (ps : List String) {k : Nat} (i : Fin k) :
    Fin (ps ++ inferredNames k).length := ⟨ps.length + i.val, by simp [inferredNames]⟩

/-- Embed the rigid slots first and quantify remaining metavariables
in order of first occurrence in the complete arrow type. -/
def quantifyFormals (ps : List String) (a : Pattern ps.length) (xs : List Nat) :
    Ty (ps ++ inferredNames xs.length).length :=
  let rigid := fun i => Ty.param (writtenSlot ps xs.length i)
  let fresh := fun (i : Fin xs.length) => Ty.param (freshSlot ps i)
  Pattern.decode rigid (fun x => (Pattern.quantify xs x).subst fresh) a

/-- Use the de Bruijn order for the domains. Reserve one unknown per
binder before instantiating any global. Hidden instance variables cannot
be generalized. Only the resulting type crosses into the body checker. -/
def inferFormals (fuel : Nat) (w : World) (ns : Namespace) (e : Surface.Expr)
    (original : Surface.Diagnostic) : Check {sig // InferredFormals w ns e.val sig} := do
  let ts := Source.node e.val
  let ps := annotationParams e.val
  let spine := formals e.val
  if h : ts ≠ [] ∧ spine.1 ≠ [] then
    let some fs := spine.1.reverse.mapM simple | throw original
    let ls := fs.map (·.1.val)
    let (body, ret) := resultType spine.2
    let some u := resolveExpr w.signatures ns fuel ls ⟨e.span, body⟩ | throw original
    let g := generate (n := ps.length) (fun i => .var i.val) ls.length u.val
    let lower := fun t => (lowerTypeIn ns ps fuel t).map Subtype.val
    let expected ← ret.mapM lower
    let mut eqs := g.problem expected
    for ((_, dom), i) in fs.zipIdx do
      if let some t := dom then
        eqs := (.var i, Pattern.encode Pattern.rigid (← lower t)) :: eqs
    let some μ := solve eqs | reject original.span (original.message ++ " (inconsistent type constraints)")
    let r := Result.mk g μ
    let arrow := (List.range ls.length).foldl (fun b i => Pattern.arrow (.var i) b) g.type
    let a := arrow.subst μ
    let xs := a.vars.eraseDups
    unless r.residuals.all (xs.contains ·) do
      reject e.span "ambiguous hidden type in annotated definition"
    let sig : Signature := ⟨ps ++ inferredNames xs.length, quantifyFormals ps a xs⟩
    if ok : sig.UsesParams then
      let formed ← gather fun i : Fin ts.length => lowerTypeIn ns ps fuel (ts.get i)
      let finish := fun grouped => (⟨sig, h.1, h.2, (fun i => ⟨_, (formed i).property⟩),
        ⟨xs.length, rfl⟩, ok, grouped⟩ : {sig // InferredFormals w ns e.val sig})
      if clear : TupleShape.clear sig.result then return finish (.inl clear)
      let some group := Shape.readNode w ns sig.params [] Fin.elim0 (.empty _) fuel e.val sig.result
        | reject e.span "unknown tuple grouping in annotated definition"
      return finish (.inr ⟨group.val, group.property⟩)
    else reject e.span "duplicate or ambiguous annotation parameters"
  else throw original

end Annotation
end Silmaril.Logic.Lem.Elaboration

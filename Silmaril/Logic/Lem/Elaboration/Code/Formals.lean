module

public import Silmaril.Logic.Lem.Elaboration.Shape.Expression
public import Silmaril.Logic.Lem.Elaboration.Resolve.Proposal

/-! # Joint inference for ordinary annotated and omitted function types -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core Inference

/-- Fully written annotations form directly. A partial formal has a
template with every written name in scope and each hole recoverable. -/
abbrev Annotation.DomainType (ns : Namespace) (ps : List String) (t : Surface.Ty) :=
  {a // TypeIn ns ps t.val a} ⊕ PartialDomain.Template ns ps t

/-- Source types must form before any inferred parameters are introduced.
All parameters, including the fresh suffix, must be observable in an
instance. The original RHS must also lower at this exact signature. -/
structure InferredFormals (w : World) (ns : Namespace) (e : Surface.ExprNode) (sig : Signature) : Prop where
  written : Annotation.Source.node e ≠ []
  function : (Annotation.formals e).1 ≠ []
  formed : ∀ i : Fin (Annotation.Source.node e).length,
    Nonempty (Annotation.DomainType ns (annotationParams e) ((Annotation.Source.node e).get i))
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

/-- The suffix holds rigid constraints for inner expression ascriptions.
No new names enter the checked term or the public namespace. Index from
the end so a local binder cannot shift a constraint onto another one. -/
def ascriptionSlot {n} (ts : List (Ty n)) (d : Nat) (a : Ty n) : Option (Fin d) := do
  let i ← ts.finIdxOf? a
  if h : ts.length ≤ d then return ⟨d - ts.length + i.val, by omega⟩ else none

def withAscriptions {n} (ls : List String) (ts : List (Ty n)) :=
  ls ++ List.replicate ts.length ""

def constraintContext {n} (ls : List String) (ts : List (Ty n))
    (i : Fin (withAscriptions ls ts).length) : Pattern n :=
  if h : i.val < ls.length then .var i.val
  else
    let t := ts[i.val - ls.length]'(by have := i.isLt; simp [withAscriptions] at this; omega)
    Pattern.encode Pattern.rigid (.arr t t)

/-- Apply a private local of type `a → a` to the ascribed child
for constraint generation only. The ordinary proposal traversal
preserves binder scopes. The final checker sees the original ascription. -/
def generateBody (w : World) (ns : Namespace) (ps ls : List String) (fuel : Nat)
    (e : Surface.Expr) : Option (Σ d, Generated w.frag ps.length d) := do
  if let some u := resolveExpr w.signatures ns fuel ls e then
    return ⟨_, generate (fun i => .var i.val) ls.length u.val⟩
  let lower := fun t => ((lowerTypeIn ns ps fuel t).toOption.map Subtype.val)
  let ts ← (Source.node e.val).mapM lower
  guard (!ts.isEmpty)
  let u ← proposalTree w.signatures ns (Hom.id _) (fun _ => none) (fun _ => none)
    fuel (withAscriptions ls ts) e (ascription := fun d t => (lower t).bind (ascriptionSlot ts d))
  return ⟨_, generate (constraintContext ls ts) ls.length u⟩

def readDomain (ns : Namespace) (ps : List String) (fuel : Nat) (t : Surface.Ty) :
    Check (DomainType ns ps t) :=
  match lowerTypeIn ns ps fuel t with
  | .ok a => .ok (.inl a)
  | .error err =>
    match PartialDomain.template? ns ps fuel t with
    | none => .error err
    | some u => .ok (.inr u)

/-- New holes start above all the preceding formal and body variables. -/
def DomainType.constraint {ns ps t} (start : Nat) : DomainType ns ps t → Pattern ps.length × Nat
  | .inl a => (Pattern.encode Pattern.rigid a.val, start)
  | .inr u => (u.pattern start, start + u.holes)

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
    let some ⟨_, g⟩ := generateBody w ns ps ls fuel ⟨e.span, body⟩ | throw original
    let lower := fun t => (lowerTypeIn ns ps fuel t).map Subtype.val
    let expected ← ret.mapM lower
    let mut eqs := g.problem expected
    let mut next := g.next
    for ((_, dom), i) in fs.zipIdx do
      if let some t := dom then
        let (a, fresh) := (← readDomain ns ps fuel t).constraint next
        eqs := (.var i, a) :: eqs
        next := fresh
    let some μ := solve eqs | reject original.span (original.message ++ " (inconsistent type constraints)")
    let r := Result.mk {g with next} μ
    let arrow := (List.range ls.length).foldl (fun b i => Pattern.arrow (.var i) b) g.type
    let a := arrow.subst μ
    let xs := a.vars.eraseDups
    unless r.residuals.all (xs.contains ·) do
      reject e.span "ambiguous hidden type in annotated definition"
    let sig : Signature := ⟨ps ++ inferredNames xs.length, quantifyFormals ps a xs⟩
    if ok : sig.UsesParams then
      let formed ← gather fun i : Fin ts.length => readDomain ns ps fuel (ts.get i)
      let finish := fun grouped => (⟨sig, h.1, h.2, (fun i => ⟨formed i⟩),
        ⟨xs.length, rfl⟩, ok, grouped⟩ : {sig // InferredFormals w ns e.val sig})
      if clear : TupleShape.clear sig.result then return finish (.inl clear)
      let some group := Shape.readNode w ns sig.params [] Fin.elim0 (.empty _) fuel e.val sig.result
        | reject e.span "unknown tuple grouping in annotated definition"
      return finish (.inr ⟨group.val, group.property⟩)
    else reject e.span "duplicate or ambiguous annotation parameters"
  else throw original

end Annotation
end Silmaril.Logic.Lem.Elaboration

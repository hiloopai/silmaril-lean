module

public import Silmaril.Logic.Lem.Elaboration.Shape.Expression
public import Silmaril.Logic.Lem.Elaboration.Resolve.Proposal

/-! # Joint inference for ordinary annotated and omitted function types -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core Inference

/-- Fully written annotations form directly. A partial annotation has a
template with every written name in scope and each hole recoverable. -/
abbrev Annotation.DomainType (ns : Namespace) (ps : List String) (t : Surface.Ty) :=
  {a // TypeIn ns ps t.val a} ⊕ PartialDomain.Template ns ps t

namespace Annotation

/-- The outer result ascription contributes a constraint. Parentheses
and blocks around it are transparent. Keep the original node for lowering. -/
def resultType : Surface.ExprNode → Surface.ExprNode × Option Surface.Ty
  | .paren ⟨_, e⟩ | .block ⟨_, e⟩ => resultType e
  | .typed e t => (e.val, some t)
  | e => (e, none)

def partialType (t : Surface.Ty) : Bool :=
  (PartialDomain.numberWith (PartialDomain.written t) t 0).any (·.2 != 0)

/-- An ascribed value such as `([] : list _)` can have no
leading formals and still require generalization. -/
def partialResult (e : Surface.ExprNode) : Bool :=
  (resultType e).2.any partialType

def partialPattern (p : Surface.Pattern) : Bool :=
  (simple p).isNone && (Source.pattern p.val).any partialType

end Annotation

/-- Source types must form before any inferred parameters are introduced.
All parameters, including the fresh suffix, must be observable in an
instance. The original RHS must also lower at this exact signature. -/
structure InferredFormals (w : World) (ns : Namespace) (e : Surface.ExprNode) (sig : Signature) : Prop where
  written : Annotation.Source.node e ≠ []
  eligible : (Annotation.formals e).1 ≠ [] ∨ Annotation.partialResult e
  formed : ∀ i : Fin (Annotation.Source.node e).length,
    Nonempty (Annotation.DomainType ns (annotationParams e) ((Annotation.Source.node e).get i))
  names : ∃ n, sig.params = annotationParams e ++ inferredNames n
  used : sig.UsesParams
  grouped : TupleShape.clear sig.result ∨
    ∃ k : Shape.Scheme sig.scheme, Shape.Of w ns sig.params [] Fin.elim0 (.empty _) e k

namespace Annotation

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

/-- The suffix holds constraints for inner expression ascriptions.
No new names enter the checked term or the public namespace. Index from
the end so a local binder cannot shift a constraint onto another one. -/
def ascriptionSlot {α : Type} [BEq α] (ts : List α) (d : Nat) (a : α) : Option (Fin d) := do
  let i ← ts.finIdxOf? a
  if h : ts.length ≤ d then return ⟨d - ts.length + i.val, by omega⟩ else none

def withAscriptions {α : Type} (ls : List String) (ts : List α) :=
  ls ++ List.replicate ts.length ""

/-- The private function constrains the child and the result to the
same pattern, which can contain both rigid names and fresh holes. -/
def slotContext {n} {α : Type} (ls : List String) (ts : List α) (encode : α → Pattern n)
    (i : Fin (withAscriptions ls ts).length) : Pattern n :=
  if h : i.val < ls.length then .var i.val
  else
    let t := ts[i.val - ls.length]'(by have := i.isLt; simp [withAscriptions] at this; omega)
    Pattern.arrow (encode t) (encode t)

abbrev constraintContext {n} (ls : List String) (ts : List (Ty n)) :=
  slotContext ls ts (Pattern.encode Pattern.rigid)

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

/-- Reserve disjoint blocks for the written occurrences. Even identical
partial annotations can have different instances. Byte offsets identify
sites only in the proposal. The final check uses the original type. -/
def innerConstraints (ns : Namespace) (ps : List String) (fuel : Nat) :
    List Surface.Ty → Nat → Option (List (Nat × Pattern ps.length) × Nat)
  | [], start => some ([], start)
  | t :: rest, start => do
    let (a, fresh) := (← (readDomain ns ps fuel t).toOption).constraint start
    let (slots, next) ← innerConstraints ns ps fuel rest fresh
    return ((t.span.start.offset, a) :: slots, next)

/-- Only the proposal contains private function applications. Preserve
type-based lookup for complete annotations, including unlocated trees. -/
def generateBody (w : World) (ns : Namespace) (ps ls : List String) (fuel : Nat)
    (e : Surface.Expr) : Option (Σ d, Generated w.frag ps.length d) := do
  if let some u := resolveExpr w.signatures ns fuel ls e then
    return ⟨_, generate (fun i => .var i.val) ls.length u.val⟩
  let ts := Source.node e.val
  guard (!ts.isEmpty)
  let tree := fun names slot => proposalTree w.signatures ns (Hom.id _) (fun _ => none)
    (fun _ => none) fuel names e (ascription := slot)
  let lower := fun t => (lowerTypeIn ns ps fuel t).toOption.map Subtype.val
  if let some full := ts.mapM lower then
    let u ← tree (withAscriptions ls full) fun d t => (lower t).bind (ascriptionSlot full d)
    return ⟨_, generate (constraintContext ls full) ls.length u⟩
  let (slots, next) ← innerConstraints ns ps fuel ts ls.length
  let offsets := slots.map Prod.fst
  guard (decide offsets.Nodup)
  let u ← tree (withAscriptions ls slots) fun d t => ascriptionSlot offsets d t.span.start.offset
  return ⟨_, generate (slotContext ls slots Prod.snd) next u⟩

/-- Temporary slots for an ordinary pattern proposal. The lists grow
in reverse allocation order. The original patterns are checked separately. -/
structure FormalSlots (n : Nat) where
  names : List String := []
  written : List (Pattern n × Surface.Ty) := []

/-- Reserve one slot for each variable, including anonymous tuple
components. No identifier in parsed source is the empty string. -/
def FormalSlots.bind {n} (name : String) (t : Option Surface.Ty) : StateT (FormalSlots n) Option (Pattern n) := do
  let s ← get
  let a : Pattern n := .var s.names.length
  let written := if let some ty := t then (a, ty) :: s.written else s.written
  set (FormalSlots.mk (name :: s.names) written)
  return a

/-- Visit the nearest binders first, but constrain the entire domain
in source order. Products here are only Core constraints. Grouping
and the projection of each binder are rechecked on the original tree. -/
def formalDomain {n} : Nat → Surface.Pattern → StateT (FormalSlots n) Option (Pattern n)
  | 0, _ => fun _ => none
  | fuel+1, p => do
    if let some (x, ty) := simple p then return ← FormalSlots.bind x.val ty
    match p.val with
    | .wild => FormalSlots.bind "" none
    | .paren q => formalDomain fuel q
    | .typed q t =>
      let a ← formalDomain fuel q
      modify fun s => {s with written := (a, t) :: s.written}
      return a
    | .tuple qs =>
      let rev ← qs.reverse.mapM (formalDomain fuel)
      let first :: second :: rest := rev.reverse | fun _ => none
      return TupleShape.nest (fun a b => .con .prod (Fin.cases a fun _ => b)) first (second :: rest)
    | _ => fun _ => none

/-- Use the de Bruijn order for the domains. Reserve one unknown per
binder before instantiating any global. Hidden instance variables cannot
be generalized. Only the resulting type crosses into the body checker. -/
def inferFormals (fuel : Nat) (w : World) (ns : Namespace) (e : Surface.Expr)
    (original : Surface.Diagnostic) : Check {sig // InferredFormals w ns e.val sig} := do
  let ts := Source.node e.val
  let ps := annotationParams e.val
  let spine := formals e.val
  if h : ts ≠ [] ∧ (spine.1 ≠ [] ∨ partialResult e.val) then
    -- Keep the original arity and coverage diagnostics for fully
    -- written compound patterns, which already have a checking path.
    unless spine.1.all (fun p => (simple p).isSome) || ts.any partialType do throw original
    let some (domains, slots) := (spine.1.reverse.mapM (formalDomain (n := ps.length) fuel)) {} | throw original
    let ls := slots.names.reverse
    let (body, ret) := resultType spine.2
    let some ⟨_, g⟩ := generateBody w ns ps ls fuel ⟨e.span, body⟩ | throw original
    let mut eqs := g.constraints
    let mut next := g.next
    if let some t := ret then
      let (a, fresh) := (← readDomain ns ps fuel t).constraint next
      eqs := (g.type, a) :: eqs
      next := fresh
    for (dom, t) in slots.written.reverse do
      let (a, fresh) := (← readDomain ns ps fuel t).constraint next
      eqs := (dom, a) :: eqs
      next := fresh
    let some μ := solve eqs | reject original.span (original.message ++ " (inconsistent type constraints)")
    let r := Result.mk {g with next} μ
    let arrow := domains.foldl (fun b a => Pattern.arrow a b) g.type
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

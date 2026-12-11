module

public import Silmaril.Logic.Lem.Sugar.Adapter.Defs
import all Silmaril.Logic.Lem.Sugar.Adapter.Constraints
import Silmaril.Logic.Lem.Recursion.Spine.Import

/-! # Monotype hints for collections, quantifiers and do blocks -/

public section
namespace Silmaril.Logic.Lem.Sugar.Adapter
open Core
open Elaboration (World Namespace)
open Inference (Head Equations)

/-- A later element can disambiguate an earlier empty or overloaded one. -/
def literalHint (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (src : Surface.Expr) : Option (Ty ps.length) := do
  guard (src.val matches .list (_ :: _ :: _) | .set (_ :: _ :: _))
  carrierHint w ns ps ls Γ 256 src

/-- Recover a list type from an annotation later in a cons chain.
Both scope and installed scheme must designate List.(::). The recursive
checker still elaborates the original operator and both operands. -/
def consHint (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (src : Surface.Expr) : Option (Ty ps.length) := do
  guard (src.val matches .cons ..)
  guard (!ls.contains "::" && (Elaboration.resolveExpr w ns 256 ls src).isNone)
  let ⟨key, _⟩ ← (ns.resolve src.span ["::"]).toOption
  guard (key == Recursion.Spine.Cons.key)
  let ⟨sig, _⟩ ← w.lookup key
  guard (sig = Recursion.Spine.Cons.scheme)
  let start := {next := 1, schemes := [(key, sig)] : Constraints ps.length}
  let acc := constrain w ns ps 256 ls (fun i => rigid (Γ i)) start src (some (.var 0))
  let ty ← determined ((← Inference.solve acc.equations) 0)
  guard (TupleShape.clear ty)
  return ty

/-- Guide an unannotated function from fields in its own lexical scope.
Require a whole arrow with no unresolved variables or ambiguous products.
The recursive checker validates all original patterns and operands. -/
def fieldArrow (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (src : Surface.Expr) (records? : Option RecordHints) : Option (Ty ps.length) := do
  let .lambda qs _ := src.val | none
  guard (records?.isSome && qs.any (fun q => Elaboration.simple q matches some (_, none)))
  let acc := constrain w ns ps 256 ls (fun i => rigid (Γ i)) {next := 1, records?} src (some (.var 0))
  guard acc.usedField
  let a ← determined ((← Inference.solve acc.equations) 0)
  guard (TupleShape.clear a)
  return a

/-- For a local collection or record literal, infer a whole monotype from its uses. Slot
zero belongs to the outer let. The initializer sees only the old scope. -/
def localHint (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (b : Surface.Binding Surface.Expr) (body : Surface.Expr) (ty : Option (Ty ps.length))
    (records? : Option RecordHints := none) :
    Option (Ty ps.length) := do
  let (x, rhs) ← Elaboration.bindingRhs b
  guard ((rhs.val matches .set _ | .list _ | .comprehension ..) ||
    (records?.isSome && (rhs.val matches .record none _)))
  guard (ns.constructorAt [x.val]).isNone
  let e : Surface.Expr := ⟨body.span, .letIn b body⟩
  let acc := constrain w ns ps 256 ls (fun i => rigid (Γ i)) {next := 0, records?} e (ty.map rigid)
  determined ((← Inference.solve acc.equations) 0)

private def collect (w : World) (ns : Namespace) (ps : List String) (s : Search ps.length)
    (e : Surface.Expr) (a : Option (Inference.Pattern ps.length)) : Search ps.length :=
  {s with acc := constrain w ns ps 256 s.names s.types s.acc e a}

/-- Generalize the exported arrow only. Remaining internal holes have
to be solved during the rigid body check. No term crosses this boundary. -/
def proposeBinding (p : Profile) (w : World) (ns : Namespace) (rhs : Surface.Expr) : Option Scheme := do
  let (params, body) := Elaboration.Annotation.formals rhs.val
  let sugar := body matches .doBlock .. | .quant .. | .comprehension .. | .set []
  guard (sugar || (p.records?.isSome && !params.isEmpty))
  let start : Search 0 := ⟨[], Fin.elim0, {next := params.length, records? := p.records?}⟩
  let s ← params.zipIdx.foldlM (fun s (q, i) => pattern w ns [] s.names q (.var i) s) start
  let (s, out) ← match body with
    | .doBlock path bs result => do
      let m ← p.resolveMonad w.frame ns path
      actionScope w ns [] (collect w ns []) s m.t bs result none
    | _ =>
      let out := Inference.Mono.var s.acc.next
      let acc := constrain w ns [] 256 s.names s.types {s.acc with next := s.acc.next + 1}
        ⟨rhs.span, body⟩ (some out)
      pure ({s with acc}, out)
  guard (sugar || s.acc.usedField)
  let μ ← Inference.solve s.acc.equations
  let arrow := (List.range params.length).foldr (fun i t => Inference.Pattern.arrow (.var i) t) out
  let scheme := Inference.Pattern.scheme (arrow.subst μ)
  -- A closed comprehension can often synthesize a ground type even
  -- if an element such as a match needs another expression hook.
  if params.isEmpty && (body matches .comprehension ..) && s.acc.skipped then
    guard (scheme.arity == 0)
  guard (TupleShape.clear scheme.body)
  return scheme

/-- A signed Boolean export may have a type parameter used only by an
unrestricted domain. Match a single such slot to a single unused name.
Never guess a carrier, or assign a slot to a name used by the matrix. -/
private def unusedDomain (ps : List String) (bs : List Source.Binder) (body : Surface.Expr)
    (eqs : Equations (@Head.arity ps.length))
    (inputs : List (Option (Ty ps.length))) : List (Option (Ty ps.length)) := Id.run do
  if one : ps.length = 1 then
    let some names := Elaboration.universalNames bs | return inputs
    let [(x, i)] := (names.zip inputs).zipIdx.filterMap
      (fun ((name, a), i) => if a.isNone then some (name, i) else none) | return inputs
    -- An implicit set closes its own syntactic candidates but can still
    -- refer to an outer binder. A use then constrains its original slot.
    if eqs.any (fun (a, b) => a.vars.contains i || b.vars.contains i) then return inputs
    if (Source.candidates body).contains x || !(Elaboration.annotationParams body.val).isEmpty then
      return inputs
    return inputs.map (fun a => a <|> some (.param ⟨0, by omega⟩))
  else return inputs

/-- Each domain or action sees the previous scope. Uses in the body,
element or result can constrain earlier inputs, even across shadowing. -/
def binderTypes (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (src : Surface.Expr) (element ty : Option (Ty ps.length)) (monad? : Surface.Path → Option (Ty 1))
    (records? : Option RecordHints := none) :
    List (Option (Ty ps.length)) := Id.run do
  let start : Search ps.length := ⟨ls, fun i => rigid (Γ i), {next := 0, records?}⟩
  let expr := collect w ns ps
  let query := fun (bs : List Source.Binder) guard (elem : Option Surface.Expr) => do
    let s ← queryScope w ns ps expr start bs
    let s := expr s guard (some (rigid .bool))
    let s := (elem.map fun e => expr s e (element.map rigid)).getD s
    let inputs := s.solve bs.length
    if elem.isNone && ls.isEmpty && !s.acc.skipped then
      return unusedDomain ps bs guard s.acc.equations inputs
    return inputs
  let result := match src.val with
    | .quant _ bs body => query bs body none
    | .comprehension false e bs g => query (Source.setBinders ns ls e bs) g (some e)
    | .comprehension true e bs g => query bs g (some e)
    | .doBlock path bs result => do
      let (s, _) ← actionScope w ns ps expr start (← monad? path) bs result (ty.map rigid)
      return s.solve bs.length
    | _ => none
  return result.getD []

end Silmaril.Logic.Lem.Sugar.Adapter

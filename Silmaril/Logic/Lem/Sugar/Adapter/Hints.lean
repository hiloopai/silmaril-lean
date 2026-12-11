module

public import Silmaril.Logic.Lem.Sugar.Adapter.Defs
import Silmaril.Logic.Lem.Elaboration.Code.Claims
import Silmaril.Logic.Lem.Recursion.Spine.Import

/-! # Monotype hints for collections, quantifiers and do blocks -/

public section
namespace Silmaril.Logic.Lem.Sugar.Adapter
open Core
open Elaboration (World Namespace)
open Inference (Head Equations)

private structure Constraints (n : Nat) where
  next : Nat
  equations : Equations (@Head.arity n) := []
  /-- Reuse plain schemes within this world and namespace. Each use
  still gets fresh variables after resolving the local scope. -/
  schemes : List (Elaboration.Key × Scheme) := []
  records? : Option RecordHints := none
  usedField : Bool := false
  /-- Did a child fall outside the constraint collector? A hole left by
  such a child does not warrant generalizing a collection definition. -/
  skipped : Bool := false

private def Constraints.skip {n} (s : Constraints n) := {s with skipped := true}

/-- Each label occurrence gets fresh parameters. Sharing the receiver
type ties all the fields of one literal or update to the same instance. -/
private def Constraints.field {n} (s : Constraints n) (ns : Namespace) (label : Surface.Path)
    (owner slot : Inference.Pattern n) : Constraints n :=
  match s.records?.bind (·.field? ns label) with
  | none => s.skip
  | some sig =>
    let eq := (Inference.Pattern.arrow owner slot, Inference.instantiate sig s.next)
    {s with next := s.next + sig.arity, equations := eq :: s.equations, usedField := true}

private abbrev rigid {n : Nat} := Inference.Pattern.encode Inference.Pattern.rigid (n := n)

private def collection {n : Nat} (isList : Bool) (a : Inference.Pattern n) : Inference.Pattern n :=
  if isList then .con .list fun _ => a else .con (.named Sets.head Fin.elim0) fun _ => a

private def determined {n : Nat} (a : Inference.Pattern n) : Option (Ty n) :=
  if a.vars.isEmpty then some (Inference.Pattern.decode Ty.param (fun _ => .bool) a) else none

private def product {n : Nat} (a b : Inference.Pattern n) : Inference.Pattern n :=
  .con .prod (Fin.cases a fun _ => b)

/-- First component and the given number of trailing components. -/
private def tupleType {n : Nat} (first : Nat) : Nat → Inference.Pattern n
  | 0 => .var first
  | k+1 => product (.var first) (tupleType (first + 1) k)

private structure Search (n : Nat) where
  names : List String
  types : Fin names.length → Inference.Pattern n
  acc : Constraints n

namespace Search
variable {n : Nat}

private def bind (s : Search n) (x : Surface.Name) (a : Inference.Pattern n) : Search n :=
  ⟨x.val :: s.names, Fin.cases a s.types, s.acc⟩

private def equate (s : Search n) (a b : Inference.Pattern n) (fresh := 0) : Search n :=
  { s with acc := {s.acc with next := s.acc.next + fresh, equations := (a, b) :: s.acc.equations} }

/-- Input variables occupy the initial slots in written order. An
unresolved input leaves a hole without shifting any later hints. -/
private def solve (s : Search n) (count : Nat) : List (Option (Ty n)) :=
  match Inference.solve s.acc.equations with
  | none => []
  | some μ => (List.range count).map fun i => determined (μ i)

end Search

/-- Gather equations only. Constructor identities use the scope preceding
the whole pattern. The pattern resolver checks views, arity and linearity. -/
private def pattern (w : World) (ns : Namespace) (ps outer : List String) (p : Surface.Pattern)
    (a : Inference.Pattern ps.length) (s : Search ps.length) : Option (Search ps.length) := do
  let first := s.acc.next
  match p with
  | ⟨_, .wild⟩ => return s
  | ⟨_, .lit (.bool _)⟩ => return s.equate a (rigid .bool)
  | ⟨_, .lit _⟩ => return s
  | ⟨_, .add x _⟩ => return (s.equate a (rigid .nat)).bind x a
  | ⟨_, .paren p⟩ => pattern w ns ps outer p a s
  | ⟨_, .alias p x⟩ => return (← pattern w ns ps outer p a s).bind x a
  | ⟨_, .typed p ty⟩ =>
    let t ← (Elaboration.lowerTypeIn ns ps 256 ty).toOption
    pattern w ns ps outer p a (s.equate a (rigid t.val))
  | ⟨_, .list xs⟩ =>
    let item := Inference.Mono.var first
    xs.foldlM (fun s p => pattern w ns ps outer p item s) (s.equate a (collection true item) 1)
  | ⟨_, .cons h t⟩ =>
    let item := Inference.Mono.var first
    let s ← pattern w ns ps outer h item (s.equate a (collection true item) 1)
    pattern w ns ps outer t a s
  | ⟨_, .tuple []⟩ => none
  | ⟨_, .tuple xs⟩ =>
    let s := s.equate a (tupleType first (xs.length - 1)) xs.length
    let (_, s) ← xs.foldlM (fun (i, s) p => do
      return (i + 1, ← pattern w ns ps outer p (.var i) s)) (first, s)
    return s
  | ⟨_, .record fs⟩ =>
    fs.foldlM (fun s fp =>
      let slot := Inference.Mono.var s.acc.next
      let next := {s.acc with next := s.acc.next + 1}
      pattern w ns ps outer fp.2 slot {s with acc := next.field ns fp.1 a slot}) s
  | ⟨_, .app path args⟩ =>
    let bare := path.rest.isEmpty
    let key := if bare && outer.contains path.root.val then none else ns.constructorAt (Elaboration.components path)
    if bare && args.isEmpty && key.isNone then return s.bind path.root a
    let ⟨sig, _⟩ ← w.lookup (← key)
    let fn := (List.range args.length).foldr (fun i b => Inference.Pattern.arrow (.var (first + i)) b) a
    let s := s.equate fn (Inference.instantiate sig (first + args.length)) (args.length + sig.arity)
    let (_, s) ← args.foldlM (fun (i, s) p => do
      return (i + 1, ← pattern w ns ps outer p (.var i) s)) (first, s)
    return s
  | _ => none
termination_by sizeOf p
decreasing_by
  all_goals first
    | decreasing_tactic
    | have := List.sizeOf_lt_of_mem ‹fp ∈ fs›; cases fp; simp_all; omega

/-- The latest source entry can be a body instead of a specification.
Use the preceding policy's qualified scheme at the canonical key.
Only a type crosses this boundary. The child checker still selects the
dictionaries. A shadowing local contributes its own constraint. -/
private def registeredHint {n} (w : World) (ns : Namespace) (ls : List String)
    (Γ : Fin ls.length → Inference.Pattern n) (acc : Constraints n)
    (p : Surface.Path) (a : Inference.Pattern n) : Constraints n := Id.run do
  if let some i := ls.finIdxOf? p.root.val then
    if p.rest.isEmpty then return {acc with equations := (a, Γ i) :: acc.equations}
    return acc.skip
  let .ok ⟨key, _⟩ := ns.resolve p.root.span (Elaboration.components p) | return acc.skip
  let use := fun (sig : Scheme) (s : Constraints n) =>
    {s with next := s.next + sig.arity, equations := (a, Inference.instantiate sig s.next) :: s.equations}
  if let some sig := acc.schemes.lookup key then return use sig acc
  let some ⟨sig, _, inputs⟩ := (w.claimSignatures ns).lookup key | return acc.skip
  -- A printer may reserve an ordinary monomorphic symbol. Its installed
  -- type still constrains the arguments. For other reserved schemes
  -- require a source signature from the declaring component.
  if inputs.isNone && sig.arity != 0 then return acc.skip
  return use sig {acc with schemes := (key, sig) :: acc.schemes}

/-- Allocate one slot per binder before traversing any right-hand side.
Domains see earlier names; inner names never escape the query. -/
private def queryScope (w : World) (ns : Namespace) (ps : List String)
    (expr : Search ps.length → Surface.Expr → Option (Inference.Pattern ps.length) → Search ps.length)
    (s : Search ps.length) (bs : List Source.Binder) : Option (Search ps.length) :=
  let first := s.acc.next
  let start := {s with acc := {s.acc with next := first + bs.length}}
  bs.zipIdx.foldlM (fun s (b, i) =>
    let a := Inference.Mono.var (first + i)
    match b with
    | .name x => some (s.bind x a)
    | .list p e | .set p e =>
      let input := collection (b matches .list ..) a
      pattern w ns ps s.names p a (expr s e (some input))) start

/-- The enclosing type and each element constrain the same variable.
An annotation contributes even if another hook must check its operand. -/
private def constrain (w : World) (ns : Namespace) (ps : List String) :
    Nat → (ls : List String) → (Fin ls.length → Inference.Pattern ps.length) →
      Constraints ps.length → Surface.Expr → Option (Inference.Pattern ps.length) → Constraints ps.length
  | 0, _, _, acc, _, _ => acc.skip
  | fuel+1, ls, Γ, acc, src, hint =>
    let go := constrain w ns ps fuel
    let here := go ls Γ
    let expr := fun (s : Search ps.length) e ty => {s with acc := go s.names s.types s.acc e ty}
    let split := match src.val with
      | .ident ⟨_, _ :: _⟩ | .field .. => acc.records?.bind (·.project? ns ls src.val)
      | _ => none
    if let some node := split then here acc ⟨src.span, node⟩ hint else
    match src with
    | ⟨_, .field e label⟩ =>
      let owner := Inference.Mono.var acc.next
      let slot := hint.getD (.var (acc.next + 1))
      let s := {acc with next := acc.next + 2}
      here (s.field ns label owner slot) e (some owner)
    | ⟨_, .record base fields⟩ =>
      let owner := hint.getD (.var acc.next)
      let start := {acc with next := acc.next + 1}
      let start := (base.map fun e => here start e (some owner)).getD start
      fields.foldl (fun s (label, rhs) =>
        let slot := Inference.Mono.var s.next
        let next := {s with next := s.next + 1}
        here (next.field ns label owner slot) rhs (some slot)) start
    | ⟨_, .typed e t⟩ =>
      match (Elaboration.lowerTypeIn ns ps 256 t).toOption with
      | none => acc.skip
      | some a =>
        let eqs := hint.toList.map fun v => (v, rigid a.val)
        here {acc with equations := eqs ++ acc.equations} e (some (rigid a.val))
    | ⟨_, .paren e⟩ | ⟨_, .block e⟩ => here acc e hint
    | ⟨_, .app f x⟩ =>
      let a := Inference.Pattern.arrow (.var acc.next) (hint.getD (.var (acc.next + 1)))
      let next := here {acc with next := acc.next + 2} f (some a)
      here next x (some (.var acc.next))
    | ⟨span, .binop l op r⟩ => here acc ⟨span, Elaboration.operatorApp l op r⟩ hint
    | ⟨span, .cons h t⟩ => here acc ⟨span, Elaboration.operatorApp h ⟨h.span, "::"⟩ t⟩ hint
    | ⟨_, .cases scrutinee rows⟩ =>
      if acc.records?.isNone then acc.skip else
      let a := Inference.Mono.var acc.next
      let b := Inference.Mono.var (acc.next + 1)
      let start := {acc with next := acc.next + 2}
      -- In a function expression the common scrutinee is the domain.
      -- In a match the hint constrains only the codomain.
      let (start, b) := match scrutinee with
        | some e => (here start e (some a), hint.getD b)
        | none =>
          let eqs := hint.toList.map fun fn => (fn, Inference.Pattern.arrow a b)
          ({start with equations := eqs ++ start.equations}, b)
      -- Only equations and fresh slots cross rows. Each pattern starts
      -- with the original locals and constrains the same scrutinee.
      rows.foldl (fun current (pat, rhs) =>
        match pattern w ns ps ls pat a ⟨ls, Γ, current⟩ with
        | none => current.skip
        | some nested => (expr nested rhs (some b)).acc) start
    | ⟨_, .letIn b body⟩ =>
      let a := Inference.Mono.var acc.next
      let init := fun rhs => Search.mk ls Γ (here {acc with next := acc.next + 1} rhs (some a))
      match Elaboration.bindingRhs b with
      | some (x, rhs) => (expr ((init rhs).bind x a) body hint).acc
      | none =>
        -- The initializer sees the enclosing names. A destructuring
        -- pattern shares its type and binds names only in the body.
        match b.head with
        | .value pat =>
          match pattern w ns ps ls pat a (init (Elaboration.annotate b.annotation b.body)) with
          | some nested => (expr nested body hint).acc
          | none => acc.skip
        | _ => acc.skip
    | ⟨_, .quant _ bs body⟩ =>
      let s : Search ps.length := ⟨ls, Γ, acc⟩
      let s := (hint.map fun v => s.equate v (rigid .bool)).getD s
      match queryScope w ns ps expr s bs with
      | none => s.acc.skip
      | some nested => (expr nested body (some (rigid .bool))).acc
    | ⟨_, .comprehension isList elem bs pred⟩ =>
      let item := Inference.Mono.var acc.next
      let bs := if isList then bs else Source.setBinders ns ls elem bs
      let s : Search ps.length := ⟨ls, Γ, {acc with next := acc.next + 1}⟩
      let s := (hint.map fun v => s.equate v (collection isList item)).getD s
      match queryScope w ns ps expr s bs with
      | none => s.acc.skip
      | some nested => (expr (expr nested pred (some (rigid .bool))) elem (some item)).acc
    | ⟨_, .ite c yes no⟩ =>
      let out := some (hint.getD (.var acc.next))
      let s := here {acc with next := acc.next + 1} c (some (rigid .bool))
      here (here s yes out) no out
    | ⟨_, .tuple []⟩ => acc
    | ⟨_, .tuple es⟩ =>
      let eqs := hint.toList.map fun v => (v, tupleType acc.next (es.length - 1))
      let start := {acc with next := acc.next + es.length, equations := eqs ++ acc.equations}
      (es.foldl (fun (i, s) e => (i + 1, here s e (some (.var i)))) (acc.next, start)).2
    | ⟨_, .list es⟩ | ⟨_, .set es⟩ =>
      let a : Inference.Pattern ps.length := .var acc.next
      let eqs := hint.toList.map fun v => (v, collection (src.val matches .list _) a)
      es.foldl (fun s e => here s e (some a))
        {acc with next := acc.next + 1, equations := eqs ++ acc.equations}
    | _ =>
      match Elaboration.resolveExpr w ns 256 ls src with
      | none =>
        match src.val, hint with
        | .lambda (p :: rest) body, some fn =>
          let a := Inference.Mono.var acc.next
          let b := Inference.Mono.var (acc.next + 1)
          let s : Search ps.length := ⟨ls, Γ, acc⟩
          match pattern w ns ps ls p a (s.equate fn (Inference.Pattern.arrow a b) 2) with
          | none => acc.skip
          | some nested => (expr nested (Elaboration.curry rest body) (some b)).acc
        | .ident p, some a => registeredHint w ns ls Γ acc p a
        | _, _ => acc.skip
      | some u =>
        let g := Inference.generate Γ acc.next u.val
        let eqs := hint.toList.map fun v => (v, g.type)
        {acc with next := g.next, equations := eqs ++ g.constraints ++ acc.equations}

/-- A later element can disambiguate an earlier empty or overloaded one. -/
def literalHint (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (src : Surface.Expr) : Option (Ty ps.length) := do
  guard (src.val matches .list (_ :: _ :: _) | .set (_ :: _ :: _))
  let acc := constrain w ns ps 256 ls (fun i => rigid (Γ i)) {next := 1} src (some (.var 0))
  determined ((← Inference.solve acc.equations) 0)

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

/-- Reserve an input slot for every action. Equate the whole action
with the instantiated module type before binding the payload. -/
private def actionScope (w : World) (ns : Namespace) (ps : List String)
    (s : Search ps.length) (m : Ty 1) (bs : List (Surface.Pattern × Surface.Expr))
    (result : Surface.Expr) (ty : Option (Ty ps.length)) :
    Option (Search ps.length × Inference.Pattern ps.length) := do
  let first := s.acc.next
  let atType := fun a => Inference.Pattern.encode (fun _ => a) m
  let start := {s with acc := {s.acc with next := first + bs.length}}
  let s ← bs.zipIdx.foldlM (fun s ((p, e), i) =>
    let a := Inference.Mono.var (first + i)
    let acc := constrain w ns ps 256 s.names s.types s.acc e (some (atType a))
    pattern w ns ps s.names p a {s with acc}) start
  let out := (ty.map rigid).getD (atType (.var s.acc.next))
  let acc := constrain w ns ps 256 s.names s.types {s.acc with next := s.acc.next + 1} result (some out)
  return ({s with acc}, out)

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
      actionScope w ns [] s m.t bs result none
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
  let expr := fun (s : Search ps.length) e a =>
    {s with acc := constrain w ns ps 256 s.names s.types s.acc e a}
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
      let (s, _) ← actionScope w ns ps start (← monad? path) bs result ty
      return s.solve bs.length
    | _ => none
  return result.getD []

end Silmaril.Logic.Lem.Sugar.Adapter

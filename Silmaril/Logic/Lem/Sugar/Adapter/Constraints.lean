module

public import Silmaril.Logic.Lem.Elaboration.Code.Claims
public import Silmaril.Logic.Lem.Sugar.Source.Names

/-! # Type constraints shared by sugar proposals and source grouping -/

public section
namespace Silmaril.Logic.Lem.Elaboration.Shape

/-- A module's unary action type, read in that module's own scope. -/
@[expose] def unaryT : Surface.Ty :=
  ⟨default, .app ⟨⟨default, "t"⟩, []⟩ [⟨default, .var "a"⟩]⟩

end Silmaril.Logic.Lem.Elaboration.Shape

namespace Silmaril.Logic.Lem.Sugar.Adapter
open Core
open Elaboration (World Namespace)
open Inference (Head Equations)

/-- Check `t 'a` in the module itself, using the same rigid variable and
declaration-time alias expansion as an ordinary signature. -/
abbrev unaryT := Elaboration.Shape.unaryT

abbrev MonadType (md : Namespace) :=
  {t : Ty 1 // Elaboration.TypeIn md ["a"] unaryT.val t}

@[expose] def monadType (md : Namespace) : Option (MonadType md) :=
  (Elaboration.lowerTypeIn md ["a"] 2 unaryT).toOption

/-- Optional lexical splitting and selector types for inference. These
callbacks cannot authorize a source expression or install a symbol. -/
structure RecordHints where
  project? : Namespace → List String → Surface.ExprNode → Option Surface.ExprNode
  field? : Namespace → Surface.Path → Option Scheme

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
    (s : Search ps.length) (bs : List (Surface.Binder Surface.Expr)) : Option (Search ps.length) :=
  let first := s.acc.next
  let start := {s with acc := {s.acc with next := first + bs.length}}
  bs.zipIdx.foldlM (fun s (b, i) =>
    let a := Inference.Mono.var (first + i)
    match b with
    | .name x => some (s.bind x a)
    | .list p e | .set p e =>
      let input := collection (b matches .list ..) a
      pattern w ns ps s.names p a (expr s e (some input))) start

/-- Reserve an input slot for every action. Each action and the result
must have the module type instantiated at their own payload. -/
private def actionScope (w : World) (ns : Namespace) (ps : List String)
    (expr : Search ps.length → Surface.Expr → Option (Inference.Pattern ps.length) → Search ps.length)
    (s : Search ps.length) (m : Ty 1) (bs : List (Surface.Pattern × Surface.Expr))
    (result : Surface.Expr) (hint : Option (Inference.Pattern ps.length)) :
    Option (Search ps.length × Inference.Pattern ps.length) := do
  let first := s.acc.next
  let atType := fun a => Inference.Pattern.encode (fun _ => a) m
  let start := {s with acc := {s.acc with next := first + bs.length}}
  let s ← bs.zipIdx.foldlM (fun s ((p, e), i) =>
    let a := Inference.Mono.var (first + i)
    pattern w ns ps s.names p a (expr s e (some (atType a)))) start
  let out := atType (.var s.acc.next)
  let s := {s with acc := {s.acc with next := s.acc.next + 1}}
  let s := (hint.map fun v => s.equate v out).getD s
  return (expr s result (some out), out)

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
    | ⟨_, .doBlock path bs result⟩ =>
      -- Only the unary type contributes constraints. The term checker
      -- still resolves return and bind and checks their entire schemes.
      let m := (ns.moduleAt (Elaboration.components path)).bind fun md => (monadType md.val).map Subtype.val
      match m.bind fun t => actionScope w ns ps expr ⟨ls, Γ, acc⟩ t bs result hint with
      | none => acc.skip
      | some (nested, _) => nested.acc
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

/-- Propose just the rigid result of the constraint problem. Slot zero
must be determined. This supplies neither a term nor a grouping key. -/
def carrierHint (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (fuel : Nat) (src : Surface.Expr) : Option (Ty ps.length) := do
  let acc := constrain w ns ps fuel ls (fun i => rigid (Γ i)) {next := 1} src (some (.var 0))
  determined ((← Inference.solve acc.equations) 0)

end Silmaril.Logic.Lem.Sugar.Adapter

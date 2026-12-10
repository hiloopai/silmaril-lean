module

public import Silmaril.Logic.Lem.Sugar.Adapter.Defs

/-! # Monotype hints for collections, quantifiers and do blocks -/

public section
namespace Silmaril.Logic.Lem.Sugar.Adapter
open Core
open Elaboration (World Namespace)
open Inference (Head Equations)

private structure Constraints (n : Nat) where
  next : Nat
  equations : Equations (@Head.arity n) := []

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

/-- The enclosing type and each element constrain the same variable.
An annotation contributes even if another hook must check its operand. -/
private def constrain (w : World) (ns : Namespace) (ps ls : List String)
    (Γ : Fin ls.length → Inference.Pattern ps.length) (acc : Constraints ps.length)
    (src : Surface.Expr) (hint : Option (Inference.Pattern ps.length)) : Constraints ps.length :=
  match src with
  | ⟨_, .typed e t⟩ =>
    match (Elaboration.lowerTypeIn ns ps 256 t).toOption with
    | none => acc
    | some a =>
      let eqs := hint.toList.map fun v => (v, rigid a.val)
      constrain w ns ps ls Γ {acc with equations := eqs ++ acc.equations} e (some (rigid a.val))
  | ⟨_, .paren e⟩ | ⟨_, .block e⟩ => constrain w ns ps ls Γ acc e hint
  | ⟨_, .app f x⟩ =>
    let a := Inference.Pattern.arrow (.var acc.next) (hint.getD (.var (acc.next + 1)))
    let next := constrain w ns ps ls Γ {acc with next := acc.next + 2} f (some a)
    constrain w ns ps ls Γ next x (some (.var acc.next))
  | ⟨_, .ite c yes no⟩ =>
    let out := some (hint.getD (.var acc.next))
    let s := constrain w ns ps ls Γ {acc with next := acc.next + 1} c (some (rigid .bool))
    constrain w ns ps ls Γ (constrain w ns ps ls Γ s yes out) no out
  | ⟨_, .tuple []⟩ => acc
  | ⟨_, .tuple es⟩ =>
    let eqs := hint.toList.map fun v => (v, tupleType acc.next (es.length - 1))
    let start : Constraints ps.length := ⟨acc.next + es.length, eqs ++ acc.equations⟩
    (es.foldl (fun (i, s) e => (i + 1, constrain w ns ps ls Γ s e (some (.var i)))) (acc.next, start)).2
  | ⟨_, .list es⟩ | ⟨_, .set es⟩ =>
    let a : Inference.Pattern ps.length := .var acc.next
    let eqs := hint.toList.map fun v => (v, collection (src.val matches .list _) a)
    es.foldl (fun s e => constrain w ns ps ls Γ s e (some a))
      ⟨acc.next + 1, eqs ++ acc.equations⟩
  | _ =>
    match Elaboration.resolveExpr w ns 256 ls src with
    | none => acc
    | some u =>
      let g := Inference.generate Γ acc.next u.val
      let eqs := hint.toList.map fun v => (v, g.type)
      ⟨g.next, eqs ++ g.constraints ++ acc.equations⟩
termination_by sizeOf src

/-- A later element can disambiguate an earlier empty or overloaded one. -/
def literalHint (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (src : Surface.Expr) : Option (Ty ps.length) := do
  guard (src.val matches .list (_ :: _ :: _) | .set (_ :: _ :: _))
  let acc := constrain w ns ps ls (fun i => rigid (Γ i)) {next := 1} src (some (.var 0))
  determined ((← Inference.solve acc.equations) 0)

private structure Search (n : Nat) where
  names : List String
  types : Fin names.length → Inference.Pattern n
  acc : Constraints n

namespace Search
variable {n : Nat}

private def bind (s : Search n) (x : Surface.Name) (a : Inference.Pattern n) : Search n :=
  ⟨x.val :: s.names, Fin.cases a s.types, s.acc⟩

private def equate (s : Search n) (a b : Inference.Pattern n) (fresh := 0) : Search n :=
  { s with acc := ⟨s.acc.next + fresh, (a, b) :: s.acc.equations⟩ }

private def expr (w : World) (ns : Namespace) (ps : List String) (s : Search ps.length)
    (e : Surface.Expr) (a : Option (Inference.Pattern ps.length)) : Search ps.length :=
  { s with acc := constrain w ns ps s.names s.types s.acc e a }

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

/-- Each domain or action sees the previous scope. Uses in the body,
element or result can constrain earlier inputs, even across shadowing. -/
def binderTypes (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (src : Surface.Expr) (element ty : Option (Ty ps.length)) (monad? : Surface.Path → Option (Ty 1)) :
    List (Option (Ty ps.length)) := Id.run do
  let start := fun count => (⟨ls, fun i => rigid (Γ i), {next := count}⟩ : Search ps.length)
  let expr := Search.expr w ns ps
  let extend := fun s i p rhs input =>
    pattern w ns ps s.names p (.var i) (expr s rhs (some input))
  let query := fun (bs : List Source.Binder) guard (elem : Option Surface.Expr) => do
    let s ← bs.zipIdx.foldlM (fun s (b, i) => match b with
      | .name x => some (s.bind x (.var i))
      | .list p e | .set p e => extend s i p e (collection (b matches .list ..) (.var i))) (start bs.length)
    let s := expr s guard (some (rigid .bool))
    let s := (elem.map fun e => expr s e (element.map rigid)).getD s
    return s.solve bs.length
  let result := match src.val with
    | .quant _ bs body => query bs body none
    | .comprehension false e bs g => query (Source.setBinders ns ls e bs) g (some e)
    | .comprehension true e bs g => query bs g (some e)
    | .doBlock path bs result => do
      let m ← monad? path
      let atType := fun a => Inference.Pattern.encode (fun _ => a) m
      let s ← bs.zipIdx.foldlM (fun s ((p, e), i) => extend s i p e (atType (.var i))) (start bs.length)
      let out := (ty.map rigid).getD (atType (.var s.acc.next))
      let s := expr {s with acc.next := s.acc.next + 1} result (some out)
      return s.solve bs.length
    | _ => none
  return result.getD []

end Silmaril.Logic.Lem.Sugar.Adapter

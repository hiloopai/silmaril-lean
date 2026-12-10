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

private def simple (ns : Namespace) (ps : List String) (acc : Constraints ps.length)
    (p : Surface.Pattern) (a : Inference.Pattern ps.length) :
    Option (Surface.Name × Constraints ps.length) := do
  let (x, ann) ← Elaboration.simple p
  let ann := ann.bind fun t => (Elaboration.lowerTypeIn ns ps 256 t).toOption.map Subtype.val
  return (x, {acc with equations := ann.toList.map (fun t => (a, rigid t)) ++ acc.equations})

/-- Reserve variables below the initial binder count. A domain sees precisely
the preceding names. The final predicate and element see all of them. -/
private def inferNames (w : World) (ns : Namespace) (ps : List String) (body : Surface.Expr)
    (elem : Option Surface.Expr) (ty : Option (Ty ps.length)) (ls : List String)
    (Γ : Fin ls.length → Inference.Pattern ps.length) (acc : Constraints ps.length)
    (bs : List Source.Binder) : Option (Source.Hints ps.length) := do
  let add := constrain w ns ps ls Γ
  match bs with
  | [] =>
    let acc := add acc body (some (rigid .bool))
    let acc := elem.map (fun e => add acc e (ty.map rigid)) |>.getD acc
    let μ ← Inference.solve acc.equations
    return fun x => do
      let i ← ls.finIdxOf? x.val
      determined ((Γ i).subst μ)
  | b :: rest =>
    let a : Inference.Pattern ps.length := .var rest.length
    let (x, acc) ← match b with
      | .name x => some (x, acc)
      | .list p e | .set p e => do
        let (x, acc) ← simple ns ps acc p a
        let acc := add acc e (some (collection (b matches .list ..) a))
        pure (x, acc)
    inferNames w ns ps body elem ty (x.val :: ls) (Fin.cases a Γ) acc rest

/-- In a do block later uses can determine earlier payloads. Give each
line its own variable, even if its name shadows an earlier line. -/
private def inferActions (w : World) (ns : Namespace) (ps : List String)
    (m : Ty 1) (result : Surface.Expr) (ty : Option (Ty ps.length)) (ls : List String)
    (Γ : Fin ls.length → Inference.Pattern ps.length) (acc : Constraints ps.length)
    (names : List Surface.Name) (bs : List (Surface.Pattern × Surface.Expr)) :
    Option (Source.Hints ps.length) := do
  let atType := fun a => Inference.Pattern.encode (fun _ => a) m
  match bs with
  | [] =>
    let out := (ty.map rigid).getD (atType (.var acc.next))
    let acc := constrain w ns ps ls Γ {acc with next := acc.next + 1} result (some out)
    let μ ← Inference.solve acc.equations
    return fun x => (names.finIdxOf? x).bind fun i => determined (μ i.val)
  | (p, e) :: rest =>
    let a : Inference.Pattern ps.length := .var rest.length
    let (x, acc) ← simple ns ps acc p a
    let acc := constrain w ns ps ls Γ acc e (some (atType a))
    inferActions w ns ps m result ty (x.val :: ls) (Fin.cases a Γ) acc (x :: names) rest

def actionHints (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (m : Ty 1) (bs : List (Surface.Pattern × Surface.Expr)) (result : Surface.Expr)
    (ty : Option (Ty ps.length)) : Source.Hints ps.length :=
  (inferActions w ns ps m result ty ls (fun i => rigid (Γ i)) {next := bs.length} [] bs).getD
    (fun _ => none)

/-- No guessed instantiations enter a derivation. Source.synth checks every
domain, pattern, element and predicate again through the common linker. -/
def hints (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (src : Surface.Expr) (ty : Option (Ty ps.length)) : Source.Hints ps.length :=
  let infer := fun (bs : List Source.Binder) body elem a =>
    inferNames w ns ps body elem a ls (fun i => rigid (Γ i)) {next := bs.length} bs
  let found := match src.val with
    | .quant _ bs body => infer bs body none none
    | .comprehension false e bs g => infer (Source.setBinders ns ls e bs) g (some e) ty
    | .comprehension true e bs g => infer bs g (some e) ty
    | _ => none
  found.getD (fun _ => none)

end Silmaril.Logic.Lem.Sugar.Adapter

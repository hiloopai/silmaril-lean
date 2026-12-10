module

public import Silmaril.Logic.Lem.Sugar.Adapter.Defs

/-! # Monotype hints for Lem comprehension and quantifier binders -/

public section
namespace Silmaril.Logic.Lem.Sugar.Adapter
open Core
open Elaboration (World Namespace)
open Inference (Head Equations)

private structure Constraints (n : Nat) where
  next : Nat
  equations : Equations (@Head.arity n) := []

private abbrev rigid {n : Nat} := Inference.Pattern.encode Inference.Pattern.rigid (n := n)

/-- Only the ordinary inferable fragment contributes constraints. An explicit
annotation can still constrain the result when its operand needs another hook. -/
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
  | _ =>
    match Elaboration.resolveExpr w ns 256 ls src with
    | none => acc
    | some u =>
      let g := Inference.generate Γ acc.next u.val
      let eqs := hint.toList.map fun v => (v, g.type)
      ⟨g.next, eqs ++ g.constraints ++ acc.equations⟩
termination_by sizeOf src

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
      let a := (Γ i).subst μ
      guard a.vars.isEmpty
      return Inference.Pattern.decode Ty.param (fun _ => .bool) a
  | b :: rest =>
    let a : Inference.Pattern ps.length := .var rest.length
    let (x, acc) ← match b with
      | .name x => some (x, acc)
      | .list p e | .set p e => do
        let (x, ann) ← Elaboration.simple p
        let ann := ann.bind fun t => (Elaboration.lowerTypeIn ns ps 256 t).toOption.map Subtype.val
        let acc := {acc with equations := ann.toList.map (fun t => (a, rigid t)) ++ acc.equations}
        let acc := match b, e.val with
          | .set .., .set es => es.foldl (fun s t => add s t (some a)) acc
          | .set .., _ => add acc e (some (.con (.named Sets.head Fin.elim0) fun _ => a))
          | _, _ => add acc e (some (.con .list fun _ => a))
        pure (x, acc)
    inferNames w ns ps body elem ty (x.val :: ls) (Fin.cases a Γ) acc rest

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

module

public import Silmaril.Logic.Lem.Datatype.Adapter.Policy

/-! # Specialize size-dependent constructors without guessing widths -/

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter.Runtime
open Core Elaboration

variable {P : Prepared} {w : World} (C : Runtime P w) {ns : Namespace} {ps ls : List String}
  (Γ : Ctx ps.length ls.length)

private def resultType {n} : Ty n → Ty n
  | .arr _ t => resultType t
  | t => t

private def residual {n} : Nat → Ty n → Option (Ty n)
  | 0, t => some t
  | k+1, .arr _ t => residual k t
  | _+1, _ => none

def constructor (p : Surface.Path) (hint : Option (Ty ps.length)) :
    Check (Synth w ns ps ls Γ (.ident p)) := do
  let some ⟨g, i, c⟩ := ctorKey ns p >>= P.lookupCtor C.types
    | reject p.root.span "unknown constructor"
  let some ty := hint | reject p.root.span "sized constructor requires an expected type"
  let some inst := arguments? (g.law.head i) (resultType ty)
    | reject p.root.span "incorrect constructor result type"
  let b := g.focus i c inst.sizes inst.args
  let f := C.use b
  let t := b.intro (Γ := Γ) f
  match name : (b.group.body b.index).constructorName b.tag with
  | none => reject p.root.span "expected a variant"
  | some x =>
    if h : ls.finIdxOf? p.root.val = none ∧ ctorKey ns p = some (b.header.modulePath ++ [x]) then
      let v := C.checked t [] (Step.ctor (w := w.frame) (ps := ps) (ls := ls) b t
        g.valid h.1 h.2 name (b.introduction f)) (by simp)
      return ⟨_, v⟩
    else reject p.root.span "constructor is hidden"

private def spine : Surface.ExprNode → Option (Surface.Path × Nat)
  | .ident p => some (p, 0)
  | .app ⟨_, f⟩ _ => (spine f).map fun (p, k) => (p, k+1)
  | .paren ⟨_, f⟩ | .block ⟨_, f⟩ => spine f
  | _ => none

/-- Pass the complete instance down the function spine. The ordinary
application rule checks both children and also handles partial applications. -/
def application (go : Recur w ns ps) (fn x : Surface.Expr) (hint : Option (Ty ps.length)) :
    Option (Check (Synth w ns ps ls Γ (.app fn x))) := do
  let ty ← hint
  let (p, k) ← spine fn.val
  guard (!(ls.contains p.root.val))
  let ⟨g, i, c⟩ ← ctorKey ns p >>= P.lookupCtor C.types
  let inst ← arguments? (g.law.head i) (resultType ty)
  let b := g.focus i c inst.sizes inst.args
  let .arr a r ← residual k (Ty.arrows b.arg b.self) | none
  -- Erased specialization cannot validate a grouped operand. Leave
  -- those domains to the ordinary source scheme and application rule.
  guard (TupleShape.clear a)
  return do
    let u ← requireType fn.span (.arr a r) (← go ls Γ fn (some (.arr a r)))
    let v ← requireType x.span a (← go ls Γ x (some a))
    return ⟨r, .app u.term v.term, .app u.lowers v.lowers⟩

/-- The last operand alone need not determine every parameter. Read
the complete application when an earlier slot fixes a different one.
The ordinary checker rechecks the prefix and operand at the proposal. -/
def groupedApplication (go : RecurKeys w ns ps) (δ : Shape.Locals Γ)
    (fn x : Surface.Expr) (hint group : Option (Ty ps.length)) :
    Option (Check (Synth w ns ps ls Γ (.app fn x))) := do
  let (p, k) ← spine fn.val
  guard (k > 0 && !(ls.contains p.root.val) && (ctorKey ns p).isSome)
  let fuel := 4 * x.span.stop.offset + 1
  let e : Surface.Expr := ⟨fn.span, .app fn x⟩
  let b ← hint <|> parameterHint w ns fuel ls Γ e
  guard (!TupleShape.clear b)
  let out ← group <|> (Shape.readNode w ns ps ls Γ δ fuel e.val b).map fun v => v.val.val
  let (a, r) ← Shape.arrowProposal w ns ls fuel fn.val none (some out)
  guard (r == out && (Shape.keyAt b out).isSome)
  return do
    let u ← requireType fn.span (.arr (TupleShape.lower a) b)
      (← go ls Γ δ fn (some (.arr (TupleShape.lower a) b)) (some (.arr a out)))
    let v ← requireType x.span (TupleShape.lower a) (← go ls Γ δ x (some (TupleShape.lower a)) (some a))
    return ⟨b, .app u.term v.term, .app u.lowers v.lowers⟩

end Silmaril.Logic.Lem.Datatype.Adapter.Runtime

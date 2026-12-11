module

public import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Record

/-! # Determine record instances from annotations, updates or field types -/

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter.Runtime
open Core Elaboration
variable {P : Prepared} {w : World} (C : Runtime P w) {ns : Namespace} {ps ls : List String}
  (go : Recur w ns ps) (Γ : Ctx ps.length ls.length)

/-- Recover candidate parameters from independently synthesizable fields.
Assembly checks every field at the resulting instance. -/
private def inferRecord (p : Surface.Path) (fs : Fields) :
    Check (Record P w.types ps.length) := do
  let some ⟨g, id⟩ := fieldKey ns p >>= P.lookupField C.types
    | reject p.root.span s!"unknown record field {repr (components p)}"
  let root := g.law.head id.index
  if root.numArity != 0 then reject p.root.span "sized record requires an expected type"
  let slots := g.law.fields id.index anchor id.record.tag
  let candidates := if root.arity == 0 then [] else fs.filterMap fun (path, rhs) => do
    let k ← fieldKey ns path
    let j ← (List.finRange _).find? fun j => g.header.modulePath ++ [id.record.label j] == k
    let v ← (go ls Γ rhs none).toOption
    return (slots j, v.1)
  let σ ← gather fun i =>
    match candidates.findSome? (fun (a, t) => argumentAt i a t) with
    | some t => .ok t
    | none => reject p.root.span "record parameter requires a type annotation"
  let some R := record (w := w) g id.index anchor σ | reject p.root.span "expected a record"
  return R

def recordExpr (span : Surface.Span) (base : Option Surface.Expr) (fs : Fields)
    (hint : Option (Ty ps.length)) (δ : Shape.Locals Γ := .empty _) (group : Option (Ty ps.length) := none) :
    Check (Synth w ns ps ls Γ (.record base fs)) := do
  let some (p, _) := fs.head? | reject span "empty record"
  match hb : base with
  | none =>
    let R ← match hint with
      | some ty => (C.recordAt (ns := ns) p ty).map (·.val)
      | none => inferRecord C go Γ p fs
    let v ← C.assemble (Γ := Γ) go R fs none span (by simp [Lowered]) δ group
    return hb.symm ▸ (⟨_, v⟩ : Synth w ns ps ls Γ (.record none fs))
  | some e =>
    let ⟨ty, v⟩ ← go ls Γ e hint
    let ⟨R, eq⟩ ← C.recordAt (ns := ns) p ty
    let u : Checked w ns ps ls Γ e.val R.branch.self := eq.symm ▸ v
    let result ← C.assemble go R fs (some (e, u.term)) span (lowerOne e u) δ group
    return hb.symm ▸ (⟨_, result⟩ : Synth w ns ps ls Γ (.record (some e) fs))

end Silmaril.Logic.Lem.Datatype.Adapter.Runtime

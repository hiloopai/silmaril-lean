module

public import Silmaril.Logic.Lem.Pattern.Linker.Expression.Check

/-! # Require one grouping for ambiguous results of original pattern arms -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Keys

open Core Elaboration

/-- A function may have an ambiguous domain and a clear result.
Input checking is separate. A match can itself return a function. -/
def needsResult {n : Nat} : Surface.ExprNode → Ty n → Bool
  | .cases none _, .arr _ r => !TupleShape.clear r
  | .cases .., r | .letIn .., r => !TupleShape.clear r
  | _, _ => false

variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}

/-- For a new, unannotated parameter matched immediately, the rows
can propose its domain boundaries. Never use this route for existing
locals or global scrutinees. Recheck the original function with the
composed policy at the proposed arrow. -/
def inferParameter (go : RecurKeys w ns ps) (δ : Shape.Locals Γ) (e : Surface.Expr)
    (hint group : Option (Ty ps.length)) : Option (Check (Synth w ns ps ls Γ e.val)) := do
  let .lambda [p] rhs := e.val | none
  guard group.isNone
  let .arr a b ← hint | none
  guard (!TupleShape.clear a && !TupleShape.clear b)
  let (x, none) ← simple p | none
  guard (ns.constructorAt [x.val]).isNone
  let (src, rows) ← matchBody? rhs
  let .ident ⟨y, []⟩ := src.val | none
  guard (x.val == y.val)
  let fuel := 4 * rhs.span.stop.offset + 1
  let input ← rows.findSome? fun row => Shape.armDomain ns ps fuel a row.1
  let out ← Shape.readNode w ns ps (x.val :: ls) (Γ.push a) (δ.push a (some input)) fuel rhs.val b
  return go ls Γ δ e hint (some (.arr input.val out.val.val))

/-- No new key is inferred from the erased result type. The reader
must justify one common key against *all* source arms. -/
def HasGrouping (δ : Shape.Locals Γ) {e : Surface.ExprNode} (u : Synth w ns ps ls Γ e) : Prop :=
  needsResult e u.1 → ∃ k : TupleShape.Key u.1, Shape.Of w ns ps ls Γ δ e k

def resultGrouping (δ : Shape.Locals Γ) (e : Surface.Expr) (u : Synth w ns ps ls Γ e.val) :
    Check (PLift (HasGrouping δ u)) :=
  if needed : needsResult e.val u.1 then
    match Shape.readNode w ns ps ls Γ δ (4 * e.span.stop.offset + 1) e.val u.1 with
    | none => reject e.span "unknown or conflicting pattern result grouping"
    | some k => .ok ⟨fun _ => ⟨k.val, k.property⟩⟩
  else .ok ⟨fun h => (needed h).elim⟩

/-- The common checker compares signed results with their expected key.
Without a signature, retain evidence of at least one shared grouping. -/
def checkResult (δ : Shape.Locals Γ) (e : Surface.Expr) (group : Option (Ty ps.length))
    (answer : Option (Check (Synth w ns ps ls Γ e.val))) : Option (Check (Synth w ns ps ls Γ e.val)) :=
  if group.isSome then answer else answer.map fun r => do
    let u ← r
    let _ ← resultGrouping δ e u
    return u

end Silmaril.Logic.Lem.Pattern.Linker.Keys

module

public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Source

/-! # A residual class constraint witnessed by a binary guard -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified
open Core
open Elaboration (Scope)
open Classes.Adapter (Inventory)

/-- The original infix operation and the position of a function
parameter used as one of its two operands. -/
structure Guard where
  key : Elaboration.Key
  arg : Nat

def domain? {n} : Ty n → Nat → Option (Ty n)
  | .arr a _, 0 => some a
  | .arr _ b, j+1 => domain? b j
  | _, _ => none

/-- Compare a parameter to the current head or to a local computed
in a successor arm. Never infer from a shadowed operator or parameter. -/
def rowGuard? (s : Scope) (fn : String) (args : List String) (r : Row) : Option Guard := do
  let (other, locals, test) ← match rowPattern r.1.val, r.2.val with
    | .cons p q, .ite test .. => do
      let x ← binder p
      let y ← binder q
      pure (x, [x, y], test)
    | .add y 1, .letIn b ⟨_, .ite test ..⟩ => do
      let (x, _) ← Elaboration.bindingRhs b
      pure (x.val, [x.val, y.val], test)
    | _, _ => none
  let .binop ⟨_, .ident ⟨l, []⟩⟩ op ⟨_, .ident ⟨r, []⟩⟩ := test.val | none
  let x ← if l.val == other then some r.val else if r.val == other then some l.val else none
  guard ((op.val :: fn :: locals ++ args).Nodup)
  guard (Classes.Adapter.overloaded s.visible [op.val])
  let i ← args.finIdxOf? x
  return ⟨← s.visible.values.lookup op.val, i.val⟩

/-- Planning has only a lexical namespace. Installation must establish
the guard's actual class identity and recheck all source premises. -/
def guard? (s : Scope) (b : Source.Binding) : Option Guard := do
  let .function fn args := b.head | none
  guard (s.pending.lookup fn.val).isNone
  let .cases (some _) [l, r] := b.body.val | none
  let names ← args.mapM binder
  let g ← rowGuard? s fn.val names l <|> rowGuard? s fn.val names r
  let p ← args[g.arg]?
  if let some (_, some _) := Elaboration.simple p then
    guard (!(Elaboration.Annotation.pattern p.val).isEmpty)
  return g

def publication (s : Scope) (b : Source.Binding) : Elaboration.Publication :=
  if (guard? s b).isSome then Classes.Adapter.definitionNames (Source.name b)
  else {values := [Source.name b]}

def scheme {n} (req : Classes.Requirement n) (t : Ty n) : Classes.Qualified := ⟨⟨n, t⟩, [req]⟩

/-- The nominal class and parameter come from the method or qualified
definition at the canonical key. An inline replacement of a method
preserves the requirement even if its body ignores the dictionary. -/
def Guard.signature (g : Guard) (ctx : Classes.Adapter.Context) : Option Classes.Qualified :=
  match ctx.methods.lookup g.key with
  | some ⟨c, i⟩ => some (c.signature i)
  | none => ctx.qualified.lookup g.key

/-- Two independent ways of authorizing a dictionary prefix. In the
unsigned case even the operand must mention the quantified parameter. -/
inductive Basis (info : Inventory) (s : Scope) (src : Source.Binding) (ps : List String)
    (t : Ty ps.length) (req : Classes.Requirement ps.length) : Prop where
  | signed :
      info.specs.lookup (s.key (Source.name src)) = some (ps, scheme req t) →
      s.pending.lookup (Source.name src) = some ⟨ps, .arr req.goal.dict t⟩ →
      s.visible.values.lookup (Source.name src) = some (s.key (Source.name src)) → Basis info s src ps t req
  | inferred (g : Guard) (a : Ty ps.length) :
      info.specs.lookup (s.key (Source.name src)) = none → s.pending.lookup (Source.name src) = none →
      Specification s (Source.name src) ⟨ps, t⟩ → guard? s src = some g → domain? t g.arg = some a →
      (Elaboration.Signature.mk ps a).UsesParams →
      g.signature info.context = some (scheme req (.arr a (.arr a .bool))) → Basis info s src ps t req

theorem Basis.pending {info s src ps t req sig} (h : Basis info s src ps t req)
    (hp : s.pending.lookup (Source.name src) = some sig) :
    Elaboration.Signature.mk ps (.arr req.goal.dict t) = sig := by
  cases h <;> simp_all

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified

module

public import Silmaril.Logic.Lem.Classes.Adapter.Keys
public import Silmaril.Logic.Lem.Numeric.Adapter.Check

/-! # Original operand keys under sized vector heads -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter
open Elaboration (World Namespace Check reject)
open Core (Ctx)
open Classes.Adapter (Domains)
open Elaboration.Shape (Locals Grouping)
variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Core.Ctx ps.length ls.length}

/-- Operands and expected results use the same source rules. -/
abbrev Group := Elaboration.Shape.Grouping

namespace Group
export Elaboration.Shape.Grouping (paren block vector index slice)
theorem shared {δ : Locals Γ} {e a} (h : Grouping w ns ps ls Γ δ e a) : Group w ns ps ls Γ δ e a := h
end Group

abbrev groups := Elaboration.Shape.Of
abbrev vectorWidth := Elaboration.Shape.vectorWidth
abbrev readGroup := Elaboration.Shape.readNode

/-- Check nonempty vector literals even outside a family application. -/
def Operations.hookKeys {T r} (o : Operations T w r) : Elaboration.KeyExpressionHook w :=
  fun ns ps go ls Γ δ e hint =>
    (o.hook ns ps go ls Γ e hint).map fun answer => answer.bind fun u =>
      if e.val matches .vector (_ :: _) then
        if (readGroup w ns ps ls Γ δ 512 e.val u.1).isSome then .ok u
        else reject e.span "unknown or inconsistent vector element grouping"
      else .ok u

/-- Read the keys without checking the operands a second time.
The shared application checker keeps their actual lowering premises. -/
def readDomains (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (δ : Locals Γ) (fuel : Nat) : (a : Core.Ty ps.length) → (xs : List Surface.Expr) →
    Option {v : List (Core.Ty ps.length) × Core.Ty ps.length //
      Domains (groups w ns ps ls Γ) δ a xs v.1 v.2}
  | a, [] => some ⟨([], a), .nil _⟩
  | .arr a b, x :: xs => do
    let ⟨k, hk⟩ ← readGroup w ns ps ls Γ δ fuel x.val a
    let ⟨(ds, t), ht⟩ ← readDomains w ns ps ls Γ δ fuel b xs
    return ⟨(k.val :: ds, t), .cons k hk ht⟩
  | _, _ => none

/-- Once sizes are fixed, the whole plain rank-one scheme still has to
specialize to the original grouping of *every* operand. -/
structure InstanceKeys (w : World) (ns : Namespace) (ps ls : List String) {Γ : Ctx ps.length ls.length}
    (δ : Locals Γ) (xs : List Surface.Expr) (s : Core.Scheme) (σ : Fin s.arity → Core.Ty ps.length) where
  clear : TupleShape.clear s.body
  result : Core.Ty ps.length
  domains : List (Core.Ty ps.length)
  seen : Domains (groups w ns ps ls Γ) δ (s.body.subst σ) xs domains result
  inst : Elaboration.Shape.Specialization (s := s) (TupleShape.ofClear _ clear) σ
    domains result (Elaboration.Shape.recover result)

def instanceKeys (w : World) (ns : Namespace) (ps ls : List String) {Γ : Ctx ps.length ls.length}
    (δ : Locals Γ) (xs : List Surface.Expr) (s : Core.Scheme) (σ : Fin s.arity → Core.Ty ps.length)
    (sp : Surface.Span) (fuel : Nat) : Check (InstanceKeys w ns ps ls δ xs s σ) :=
  if clear : TupleShape.clear s.body then do
    let some ⟨(ds, a), seen⟩ := readDomains w ns ps ls Γ δ fuel (s.body.subst σ) xs
      | reject sp "unknown or inconsistent numeric operand grouping"
    let some inst := Elaboration.Shape.specialize (s := s) (TupleShape.ofClear _ clear) σ ds a
        (Elaboration.Shape.recover a)
      | reject sp "undetermined or inconsistent numeric argument grouping"
    return ⟨clear, a, ds, seen, inst⟩
  else reject sp "missing grouping of the numeric signature"

end Silmaril.Logic.Lem.Numeric.Adapter

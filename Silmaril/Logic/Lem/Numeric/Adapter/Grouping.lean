module

public import Silmaril.Logic.Lem.Classes.Adapter.Keys
public import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Indexed.Defs
public import Silmaril.Logic.Lem.Numeric.Adapter.Check
import Silmaril.Logic.Lem.Elaboration.Shape.Thms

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

/-- The ordinary overload route has no constructor fallback. For a
plain family the path must designate the original constructor at the
observed nominal result and at the *exact* specialized Core scheme. -/
def InstanceOrigin {n : Nat} (w : World) (ns : Namespace) (path : Option Surface.Path)
    (out : Core.Ty n) (s : Core.Scheme) (key : Elaboration.Shape.Scheme s) : Prop :=
  TupleShape.clear s.body ∨ ∃ p k, path = some p ∧ Datatype.Adapter.IndexedName w ns p k ∧
    Pattern.Linker.Keys.ConstructorScheme w ns p (Datatype.Adapter.resultType out) ⟨s, key⟩

def instanceOrigin {n : Nat} (w : World) (ns : Namespace) (path : Option Surface.Path)
    (out : Core.Ty n) (s : Core.Scheme) :
    Option {k // InstanceOrigin w ns path out s k} :=
  if clear : TupleShape.clear s.body then some ⟨TupleShape.ofClear _ clear, .inl clear⟩
  else match path with
    | none => none
    | some p => do
      let ⟨name, hn⟩ ← Datatype.Adapter.indexedName? w ns p
      let ⟨f, hf⟩ ← Pattern.Linker.Keys.constructorScheme w ns p (Datatype.Adapter.resultType out)
      match h : f.at? s with
      | none => none
      | some k => return ⟨k, .inr ⟨p, name, rfl, hn, (f.at?_iff s k).mp h ▸ hf⟩⟩

/-- Once sizes are fixed, the whole plain rank-one scheme still has to
specialize to the original grouping of *every* operand. -/
structure InstanceKeys (w : World) (ns : Namespace) (ps ls : List String) {Γ : Ctx ps.length ls.length}
    (δ : Locals Γ) (xs : List Surface.Expr) (s : Core.Scheme) (σ : Fin s.arity → Core.Ty ps.length)
    (path : Option Surface.Path := none) where
  result : Core.Ty ps.length
  domains : List (Core.Ty ps.length)
  seen : Domains (groups w ns ps ls Γ) δ (s.body.subst σ) xs domains result
  key : Elaboration.Shape.Scheme s
  origin : InstanceOrigin w ns path result s key
  inst : Elaboration.Shape.Specialization (s := s) key σ domains result (Elaboration.Shape.recover result)

/-- Without a constructor path (in particular in dictionary search),
the old unique-grouping requirement still follows from the certificate. -/
theorem InstanceKeys.clear {δ : Locals Γ} {xs s σ} (u : InstanceKeys w ns ps ls δ xs s σ) :
    TupleShape.clear s.body := u.origin.resolve_right (by simp)

def instanceKeys (w : World) (ns : Namespace) (ps ls : List String) {Γ : Ctx ps.length ls.length}
    (δ : Locals Γ) (xs : List Surface.Expr) (s : Core.Scheme) (σ : Fin s.arity → Core.Ty ps.length)
    (sp : Surface.Span) (fuel : Nat) (path : Option Surface.Path := none) :
    Check (InstanceKeys w ns ps ls δ xs s σ path) := do
  let some ⟨(ds, a), seen⟩ := readDomains w ns ps ls Γ δ fuel (s.body.subst σ) xs
    | reject sp "unknown or inconsistent numeric operand grouping"
  let some ⟨key, source⟩ := instanceOrigin w ns path a s
    | reject sp "missing grouping of the numeric signature"
  let some inst := Elaboration.Shape.specialize (s := s) key σ ds a (Elaboration.Shape.recover a)
    | reject sp "undetermined or inconsistent numeric argument grouping"
  return ⟨a, ds, seen, key, source, inst⟩

end Silmaril.Logic.Lem.Numeric.Adapter

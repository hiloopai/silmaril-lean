module

public import Silmaril.Logic.Lem.Pattern.Linker.Keys.Check

/-! # Check pending source keys before simultaneous publication -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Keys

open Core (Ty)
open Elaboration

variable {ps : List String}

/-- A promised key must describe this very binder. At an ambiguous
carrier the grouping must be supported by the original RHS and the
binder's position in the source pattern. -/
def SupportedAt (ps : List String) (w : World) (s : Scope) (p : Surface.Pattern) (rhs : Surface.Expr)
    (a : Ty ps.length) (v : String × Ty ps.length) : Prop :=
  ∀ b ∈ s.promisedKey v.1, ∃ k : TupleShape.Key v.2,
    b = ⟨⟨ps.length, v.2⟩, k⟩ ∧ (TupleShape.clear v.2 ∨ ∃ u : TupleShape.Key a,
      Shape.Of w s.visible ps [] Fin.elim0 (.empty _) rhs.val u ∧
      Projects w s.visible ps p (some u.val) v.1 k.val)

variable {w : World} {s : Scope} {p : Surface.Pattern} {rhs : Surface.Expr} {a : Ty ps.length}

/-- Keys are optional at unsigned slots. A promise which is present
must agree at the whole quantified scheme, before carrier erasure. -/
def checkPromise (v : String × Ty ps.length)
    (input : Option {u : TupleShape.Key a // Shape.Of w s.visible ps [] Fin.elim0 (.empty _) rhs.val u})
    (ks : Hints w s.visible ps p (input.map fun u => u.val.val)) :
    Check (PLift (SupportedAt ps w s p rhs a v)) :=
  match h : s.promisedKey v.1 with
  | none => .ok ⟨by simp [SupportedAt, h]⟩
  | some b =>
    let err := reject p.span s!"cannot establish the tuple grouping in the signature of {v.1}"
    if clear : TupleShape.clear v.2 then
      let k := TupleShape.ofClear _ clear
      if eq : b = ⟨⟨ps.length, v.2⟩, k⟩ then
        .ok ⟨by simp only [SupportedAt, h, Option.mem_def, Option.some.injEq, forall_eq']
                exact ⟨k, eq, Or.inl clear⟩⟩
      else err
    else
      match input, ks with
      | some u, ks =>
        match ks.at v.1 v.2 with
        | some k =>
          if eq : b = ⟨⟨ps.length, v.2⟩, k.val⟩ then
            .ok ⟨by simp only [SupportedAt, h, Option.mem_def, Option.some.injEq, forall_eq']
                    exact ⟨k.val, eq, Or.inr ⟨u.val, u.property, k.property⟩⟩⟩
          else err
        | none => err
      | none, _ => err

/-- An ambiguous exported binder must have a projection from the
original initializer in the scope preceding *all* the new names. -/
def FromBinderAt (ps : List String) (w : World) (s : Scope) (p : Surface.Pattern) (rhs : Surface.Expr)
    (a : Ty ps.length) (v : String × Ty ps.length) (k : TupleShape.Key v.2) : Prop :=
  ∃ u : TupleShape.Key a, Shape.Of w s.visible ps [] Fin.elim0 (.empty _) rhs.val u ∧
    Projects w s.visible ps p (some u.val) v.1 k.val

structure BinderKeyAt (ps : List String) (w : World) (s : Scope) (p : Surface.Pattern) (rhs : Surface.Expr)
    (a : Ty ps.length) (v : String × Ty ps.length) where
  group : Option (TupleShape.Key v.2)
  supported : SupportedAt ps w s p rhs a v
  origin : ∀ k ∈ group, FromBinderAt ps w s p rhs a v k
  known : ¬TupleShape.clear v.2 → group.isSome

def checkBinder (v : String × Ty ps.length)
    (u : {k : TupleShape.Key a // Shape.Of w s.visible ps [] Fin.elim0 (.empty _) rhs.val k})
    (ks : Hints w s.visible ps p (some u.val.val)) : Check (BinderKeyAt ps w s p rhs a v) := do
  let promise ← checkPromise v (some u) ks
  if clear : TupleShape.clear v.2 then
    return ⟨none, promise.down, by simp, fun h => (h clear).elim⟩
  if (s.pending.lookup v.1).isSome && (s.promisedKey v.1).isNone then
    reject p.span s!"unknown tuple grouping in the signature of {v.1}"
  let some k := ks.at v.1 v.2 | reject p.span s!"unknown tuple grouping for binder {v.1}"
  return ⟨some k.val, promise.down, by
    simp only [Option.mem_def, Option.some.injEq, forall_eq']
    exact ⟨u.val, u.property, k.property⟩, fun _ => rfl⟩

/-- Validate the entire pattern even if it publishes no names. -/
def checkBindingsAt (ps : List String) {obs : @Observations w.types} (R : @Resolver w.types obs _ w.runtime ps.length)
    (s : Scope) (p : Surface.Pattern) (rhs : Surface.Expr) (a : Ty ps.length) (l : Locals ps.length) :
    Check ((i : Fin l.length) → BinderKeyAt ps w s p rhs a (l.get i)) := do
  let _ := w.types
  let _ := obs
  let some u := Shape.readNode w s.visible ps [] Fin.elim0 (.empty _) (4 * rhs.span.stop.offset + 1) rhs.val a
    | reject rhs.span "unknown tuple grouping on pattern input"
  let ks ← readUsing false w s.visible ps (fun x => !(R.head? ⟨x, []⟩).any (·.arity == 0))
    (payloads (ps := ps) R) (p.span.stop.offset + rhs.span.stop.offset + 1) p (some u.val.val)
  Datatype.Source.collect fun i => checkBinder (l.get i) u ks

abbrev Supported := SupportedAt []
abbrev FromBinder := FromBinderAt []
abbrev BinderKey := BinderKeyAt []
abbrev checkBindings {obs : @Observations w.types} (R : @Resolver w.types obs _ w.runtime 0) :=
  checkBindingsAt [] R

end Silmaril.Logic.Lem.Pattern.Linker.Keys

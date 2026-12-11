module

public import Silmaril.Logic.Lem.Pattern.Linker.Keys.Check

/-! # Check pending source keys before simultaneous publication -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Keys

open Core (Ty)
open Elaboration

/-- A promised key must describe this very binder. At an ambiguous
carrier the grouping must be supported by the original RHS and the
binder's position in the source pattern. -/
def Supported (w : World) (s : Scope) (p : Surface.Pattern) (rhs : Surface.Expr)
    (a : Ty 0) (v : String × Ty 0) : Prop :=
  ∀ b ∈ s.promisedKey v.1, ∃ k : TupleShape.Key v.2,
    b = ⟨⟨0, v.2⟩, k⟩ ∧ (TupleShape.clear v.2 ∨ ∃ u : TupleShape.Key a,
      Shape.Of w s.visible [] [] Fin.elim0 (.empty _) rhs.val u ∧
      Projects w s.visible [] p (some u.val) v.1 k.val)

variable {w : World} {s : Scope} {p : Surface.Pattern} {rhs : Surface.Expr} {a : Ty 0}

/-- Keys are optional at unsigned slots. A promise which is present
must agree at the whole monomorphic scheme, before carrier erasure. -/
def checkPromise (v : String × Ty 0)
    (input : Option {u : TupleShape.Key a // Shape.Of w s.visible [] [] Fin.elim0 (.empty _) rhs.val u})
    (ks : Hints w s.visible [] p (input.map fun u => u.val.val)) :
    Check (PLift (Supported w s p rhs a v)) :=
  match h : s.promisedKey v.1 with
  | none => .ok ⟨by simp [Supported, h]⟩
  | some b =>
    let err := reject p.span s!"cannot establish the tuple grouping in the signature of {v.1}"
    if clear : TupleShape.clear v.2 then
      let k := TupleShape.ofClear _ clear
      if eq : b = ⟨⟨0, v.2⟩, k⟩ then
        .ok ⟨by simp only [Supported, h, Option.mem_def, Option.some.injEq, forall_eq']
                exact ⟨k, eq, Or.inl clear⟩⟩
      else err
    else
      match input, ks with
      | some u, ks =>
        match ks.at v.1 v.2 with
        | some k =>
          if eq : b = ⟨⟨0, v.2⟩, k.val⟩ then
            .ok ⟨by simp only [Supported, h, Option.mem_def, Option.some.injEq, forall_eq']
                    exact ⟨k.val, eq, Or.inr ⟨u.val, u.property, k.property⟩⟩⟩
          else err
        | none => err
      | none, _ => err

/-- An ambiguous exported binder must have a projection from the
original initializer in the scope preceding *all* the new names. -/
def FromBinder (w : World) (s : Scope) (p : Surface.Pattern) (rhs : Surface.Expr)
    (a : Ty 0) (v : String × Ty 0) (k : TupleShape.Key v.2) : Prop :=
  ∃ u : TupleShape.Key a, Shape.Of w s.visible [] [] Fin.elim0 (.empty _) rhs.val u ∧
    Projects w s.visible [] p (some u.val) v.1 k.val

structure BinderKey (w : World) (s : Scope) (p : Surface.Pattern) (rhs : Surface.Expr)
    (a : Ty 0) (v : String × Ty 0) where
  group : Option (TupleShape.Key v.2)
  supported : Supported w s p rhs a v
  origin : ∀ k ∈ group, FromBinder w s p rhs a v k
  known : ¬TupleShape.clear v.2 → group.isSome

def checkBinder (v : String × Ty 0)
    (u : {k : TupleShape.Key a // Shape.Of w s.visible [] [] Fin.elim0 (.empty _) rhs.val k})
    (ks : Hints w s.visible [] p (some u.val.val)) : Check (BinderKey w s p rhs a v) := do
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
def checkBindings {obs : @Observations w.types} (R : @Resolver w.types obs _ w.runtime 0)
    (s : Scope) (p : Surface.Pattern) (rhs : Surface.Expr) (a : Ty 0) (l : Locals 0) :
    Check ((i : Fin l.length) → BinderKey w s p rhs a (l.get i)) := do
  let _ := w.types
  let _ := obs
  let some u := Shape.readNode w s.visible [] [] Fin.elim0 (.empty _) (4 * rhs.span.stop.offset + 1) rhs.val a
    | reject rhs.span "unknown tuple grouping on pattern input"
  let ks ← readUsing false w s.visible [] (fun x => !(R.head? ⟨x, []⟩).any (·.arity == 0))
    (payloads (ps := []) R) (p.span.stop.offset + rhs.span.stop.offset + 1) p (some u.val.val)
  Datatype.Source.collect fun i => checkBinder (l.get i) u ks

end Silmaril.Logic.Lem.Pattern.Linker.Keys

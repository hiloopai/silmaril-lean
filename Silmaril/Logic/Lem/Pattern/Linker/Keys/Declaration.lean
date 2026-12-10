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

/-- Validate the entire pattern even if it publishes no names. Read
the input key in the preceding namespace before any binding is added. -/
def checkBindings {obs : @Observations w.types} (R : @Resolver w.types obs _ w.runtime 0)
    (s : Scope) (p : Surface.Pattern) (rhs : Surface.Expr) (a : Ty 0) (l : Locals 0) :
    Check (PLift (∀ i : Fin l.length, Supported w s p rhs a (l.get i))) := do
  let _ := w.types
  let _ := obs
  let input := Shape.readNode w s.visible [] [] Fin.elim0 (.empty _) (rhs.span.stop.offset + 1) rhs.val a
  if input.isNone then checkUnknown rhs
  let ks ← read w s.visible [] (fun x => !(R.head? ⟨x, []⟩).any (·.arity == 0))
    (p.span.stop.offset + rhs.span.stop.offset + 1) p (input.map fun u => u.val.val)
  let all ← gather fun i : Fin l.length => checkPromise (l.get i) input ks
  return ⟨fun i => (all i).down⟩

end Silmaril.Logic.Lem.Pattern.Linker.Keys

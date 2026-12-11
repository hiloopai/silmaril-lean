module

import all Silmaril.Logic.Lem.Datatype.Nested.Source
import all Silmaril.Logic.Lem.Datatype.Nested.Induction
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The nested source signature and non-injective aliases -/

namespace Silmaril.Logic.Lem.Datatype.Nested.Tests
open Source Core
open scoped Shallow
set_option maxRecDepth 60000

private def original := lem_files% ["bush.lem" => "type nest 'a = Stop | More of 'a * nest (nest 'a)"]

private def read (E : Env) (ds : List Surface.Decl) : Option (Σ d, Checked ["Bush"] E d) := do
  let [⟨_, .types [d]⟩] := ds | none
  return ⟨d, ← (check ["Bush"] E d).toOption⟩

private def result {ss} (s : Shallow.Parsed ss) := (s.val.head?).bind fun f => read .initial f.decls
private def found := (result original).get (by lem_rfl)
private def spec := found.2.val
private def S := spec.family
private def stop : S.Tag := ⟨0, by decide +kernel⟩
private def more : S.Tag := ⟨1, by decide +kernel⟩

private theorem typed : Typed spec := found.2.property
private theorem key : spec.key more = ["Bush", "More"] := by lem_rfl
private theorem full : (S.scheme more).body = .arr (S.ty 0) (.arr (S.ty 2) (S.ty 1)) := by lem_rfl
private theorem different : (S.scheme more).body ≠ .arr (S.ty 0) (.arr (S.ty 1) (S.ty 1)) := by decide +kernel

private theorem extension (D : TypeModel) : S.Realizes (S.install D) ∧ Agrees Env.initial.heads (S.install D) D :=
  ⟨S.realizes D, S.agrees D typed.fresh⟩

-- A value with a genuine second More, at a different instantiation.
-- In a source term this is More true (More Stop Stop).
private abbrev δ : TyEnv 1 := fun _ => ⟨Bool, false⟩

attribute [local irreducible] S

section
variable {D : TypeModel} (h : S.Realizes D)

private def stopAt (n : Nat) : S.Value D δ (n+1) :=
  h.make δ n stop (fun j => (j.cast (by lem_rfl)).elim0)

private theorem depths : ∀ j, S.layout.depth more j = if j.val = 0 then 0 else 2 := by decide +kernel

private def pairAt (n : Nat) (x : S.Value D δ n) (y : S.Value D δ (2+n)) : S.Fields D δ n more :=
  fun j => if e : j.val = 0 then cast (by rw [depths, ite_eq_left e, Nat.zero_add]) x
    else cast (by rw [depths, ite_eq_right e]) y

private def inner : S.Value D δ 2 := h.make δ 1 more (pairAt (D := D) 1 (stopAt h 0) (stopAt h 2))
private def outer : S.Value D δ 1 := h.make δ 0 more (pairAt (D := D) 0 true (inner h))

private theorem selected : h.select δ more (outer h) = pairAt (D := D) 0 true (inner h) :=
  h.select_make δ more _

private theorem differentInner : inner h ≠ stopAt h 1 :=
  fun e => (show more ≠ stop by decide +kernel) ((h.make_iff δ 1 _ _ _ _).mp e).1

end

private theorem noStandard (hol : Bool) :
    (Standard.linkFiles (if hol then .hol else .isabelle) original.val).toOption.isSome = false := by
  cases hol <;> lem_rfl

private def negative := lem_files% ["bush.lem" => "type nest 'a = Stop | More of 'a * nest (nest 'a -> bool)"]
private def noSeed := lem_files% ["bush.lem" => "type nest 'a = More of 'a * nest (nest 'a)"]
private def wrong := lem_files% ["bush.lem" => "type nest 'a = Stop | More of 'a * nest (list 'a)"]
private theorem rejected :
    (result negative).isNone ∧ (result noSeed).isNone ∧ (result wrong).isNone := by
  constructor
  · lem_rfl
  · constructor <;> lem_rfl

-- A third application and a non-nullary base need no new rule.
private def tower := lem_files% ["bush.lem" =>
  "type tower 'a = Start of 'a | Up of tower (tower (tower 'a))"]

private theorem towerDepths :
    (result tower).map (fun s => List.ofFn (fun c => List.ofFn (s.2.val.depths c))) = some [[0], [3]] := by lem_rfl

private def first := lem_files% ["bush.lem" =>
  "type choose 'a 'b = 'a
   type nest 'a = Stop | More of 'a * nest (choose 'a (nest 'a))"]
private def second := lem_files% ["bush.lem" =>
  "type choose 'a 'b = 'b
   type nest 'a = Stop | More of 'a * nest (choose 'a (nest 'a))"]

private def aliasDepths {ss} (s : Shallow.Parsed ss) : Option (List (List Nat)) := do
  let f ← s.val.head?
  let ⟨_, .types ds⟩ :: rest := f.decls | none
  let E ← (declareAll ["Bush"] .initial ds).toOption
  let ⟨_, checked⟩ ← read E.val rest
  return List.ofFn (fun c => List.ofFn (checked.val.depths c))

private theorem aliases : aliasDepths first = some [[], [0, 1]] ∧ aliasDepths second = some [[], [0, 2]] := by
  constructor <;> lem_rfl

end Silmaril.Logic.Lem.Datatype.Nested.Tests

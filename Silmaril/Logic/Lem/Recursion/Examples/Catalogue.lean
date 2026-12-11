module

public import Silmaril.Logic.Lem.Shallow.Standard

/-! # Fixed scalar carriers for kernel checks of recursive source excerpts

Applications can use Standard. This client uses the same adapters on a
small numeric catalogue, avoiding casts of the closed scalar constants. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Catalogue
open Core Elaboration Library
noncomputable section

variable (base : TypeModel)

def basic (t : Surface.Target) :=
  { Basic.rules t with basis := Lem.Standard.predicateBasis (some (Lem.Standard.fullPredicates (Scalar.types base))) }

def predicate (t : Surface.Target) : Elaboration.Adapter (basic base t) (Scalar.types base) := fun _ i =>
  Library.Basic.hooks (t := t) i.rules ((Lem.Standard.predicateMap (some (Lem.Standard.fullPredicates (Scalar.types base)))).map
    (includeThrough i.primitives))

variable {base} (C : Numbers.Catalogue (Scalar.types base))

def policy :=
  let t := C.target
  let x := C.rules.union (Recursion.Source.policy t) rfl
  let y := (Classes.Adapter.rules t).union (Library.Adapter.rules t base) rfl
  (x.union (basic base t) rfl).union y rfl

def hooks : Hooks (some (policy C)) (Scalar.types base) :=
  let t := C.target
  let cls := Classes.Adapter.rules t
  let lib := Library.Adapter.rules t base
  let x := C.rules.union (Recursion.Source.policy t) rfl
  let both := Component.right (D := Scalar.types base) (a := x.union (basic base t) rfl) (b := cls.union lib rfl) rfl
  let ci := (Component.left (a := cls) (b := lib) rfl).trans both
  let li := (Component.right (a := cls) (b := lib) rfl).trans both
  let a := (C.adapter.combine (Recursion.Source.adapter t (Scalar.types base)) rfl).combine (predicate base t) rfl
  -- The examples spell out each operation. Only numeric literals need
  -- class search. Keep the class and instance declaration checks.
  let declarations : Elaboration.Adapter cls (Scalar.types base) := fun _ inc =>
    let h := Classes.Adapter.hooks inc
    { plan := h.plan, installKeys := h.installKeys }
  let b := declarations.combine (Library.Adapter.adapter t base) rfl
  (Classes.Adapter.numerals ci li rfl).orElse (a.combine b rfl).hooks

/-- The observation succeeds only if the exact parse links and the
qualified export resolves at the requested ground scheme. -/
def read {ss} (parsed : Shallow.Parsed ss) (key : Elaboration.Key) (a : Ty 0) :
    Option (@Val 0 (Scalar.types base) Fin.elim0 a) :=
  match linkFilesWith (policy C) _ (hooks C) parsed.val with
  | .error _ => none
  | .ok b => (Shallow.value? b key ⟨0, a⟩).map (fun x => x.apply Fin.elim0)

end
end Silmaril.Logic.Lem.Recursion.Examples.Catalogue

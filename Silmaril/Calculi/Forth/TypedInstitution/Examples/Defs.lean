module

public import Silmaril.Calculi.Forth.TypedInstitution.Machine.Thms
public import Silmaril.Calculi.Forth.TypedInstitution.Finite.Thms
public import Silmaril.Calculi.Forth.Typed.Examples.Thms

/-! A public one-word dictionary embedded in the typed example machine.
Its private names include an unbounded self-call. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution.Examples

open CategoryTheory Typed Typed.Examples

def dialect : Dialect Kind where
  impl := ⟨⟨Cell, Name, Unit⟩, machine⟩
  spec := spec
  calls := sig
  checked := dict_typed
  handler := safeHandler primitive_safe
  implements := primitive_safe.models

def small : Signature Kind where
  alphabet := ⟨Cell, Unit, Unit⟩
  spec := spec
  calls _ := some ⟨[], [.num]⟩
  bodies _ := some [.lit (.inr 7)]

def link : small ⟶ dialect.sig where
  map := ⟨id, fun _ => .yes, id⟩
  cell _ _ := id
  lit _ := rfl
  flag _ := id
  prim _ _ := id
  call _ _ := id
  body _ _ h := by cases h; rfl

theorem small_checked : DictTyped small.spec small.calls small.bodies := by
  intro _ _ h; cases h
  exact ⟨[.lit (.inr 7 : Cell)], rfl, ⟨.cons (.lit (.inr 7 : Cell)) .nil⟩⟩

theorem small_ranked : Ranked small.calls small.bodies (fun _ => 0) := by
  intro _ _ _ _ h; cases h
  intro w hw; cases List.mem_singleton.mp hw
  simp [targets]

theorem small_expandable : small.Expandable :=
  Signature.expandable_of_ranked small_checked small_ranked

def linked : Model small Dialect.sig := ⟨dialect, link⟩

def dup : Arrow .general small [.flag] [.flag, .flag] :=
  generalArrow (.cons (.prim (p := ()) ⟨⟨[.flag], [.flag, .flag]⟩, ⟨.flag, rfl⟩, [], rfl, rfl⟩) .nil)

def seven : CallType small.calls () [.flag] [.num, .flag] :=
  ⟨⟨[], [.num]⟩, rfl, [.flag], rfl, rfl⟩

def chooseSeven : Arrow .general small [.flag, .flag] [.num, .flag] :=
  generalArrow (.cons (.branch rfl seven seven) .nil)

def pushSeven : Arrow .general small [.flag] [.num, .flag] :=
  generalArrow (.cons (.lit (.inr 7)) .nil)

/-- Duplicate the flag before consuming it. Both arms call the same word. -/
def equation : Sentence .general small :=
  ⟨_, _, .eq (dup.seq chooseSeven) pushSeven⟩

def recurse : Arrow .general dialect.sig [] [] := generalArrow loop

def concrete : Model dialect.sig Dialect.sig := Model.concrete Dialect.sig dialect

end Silmaril.Calculi.Forth.TypedInstitution.Examples

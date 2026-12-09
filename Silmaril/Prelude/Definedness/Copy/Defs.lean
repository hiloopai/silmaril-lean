module

public import Silmaril.Prelude.Definedness.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.Data.Set.Operations

/-! # Type copies with definedness given by a set

For `s : Set α`, two transparent copies of `α` carry their own `HasDefinedness`:

* `DefinedIn s`: the defined values are those in `s`;
* `UndefinedIn s`: the undefined values are those in `s`.

Being separate types, their instances never compete with an instance on `α`. Each copy has the
underlying-value equivalence `equiv s` with `α` and the identity-on-values map `map s t` to the
copy for another set. `UndefinedIn.equivDefinedInCompl` and `DefinedIn.equivUndefinedInCompl`
pass to the complement. `Thms` states which strata these maps preserve.
-/

@[expose] public section

namespace Silmaril

universe u

variable {α : Type u}

/-- A copy of `α` whose defined values are those in `s`. -/
def DefinedIn (_s : Set α) : Type u := α

/-- A copy of `α` whose undefined values are those in `s`. -/
def UndefinedIn (_s : Set α) : Type u := α

namespace DefinedIn

/-- The underlying value. -/
def equiv (s : Set α) : DefinedIn s ≃ α := Equiv.refl α

instance (s : Set α) : HasDefinedness (DefinedIn s) := ⟨fun x => equiv s x ∈ s⟩

/-- The same value, in the copy for `t`. -/
def map (s t : Set α) (x : DefinedIn s) : DefinedIn t := (equiv t).symm (equiv s x)

end DefinedIn

namespace UndefinedIn

/-- The underlying value. -/
def equiv (s : Set α) : UndefinedIn s ≃ α := Equiv.refl α

instance (s : Set α) : HasDefinedness (UndefinedIn s) := ⟨fun x => equiv s x ∉ s⟩

/-- The same value, in the copy for `t`. -/
def map (s t : Set α) (x : UndefinedIn s) : UndefinedIn t := (equiv t).symm (equiv s x)

/-- Undefined in `s` is defined in the complement of `s`. -/
def equivDefinedInCompl (s : Set α) : UndefinedIn s ≃ DefinedIn sᶜ :=
  (equiv s).trans (DefinedIn.equiv sᶜ).symm

end UndefinedIn

/-- Defined in `s` is undefined in the complement of `s`. -/
def DefinedIn.equivUndefinedInCompl (s : Set α) : DefinedIn s ≃ UndefinedIn sᶜ :=
  (equiv s).trans (UndefinedIn.equiv sᶜ).symm

end Silmaril

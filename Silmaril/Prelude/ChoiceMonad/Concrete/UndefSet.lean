module

public import Silmaril.Prelude.UndefSet.Defs

@[expose] public section

namespace Silmaril.UndefSet

universe u

variable {α β : Type u}

def values : UndefSet α → Set α
  | .defined s => s
  | .undef => ∅

noncomputable def bind (s : UndefSet α) (f : α → UndefSet β) : UndefSet β :=
  open Classical in
  match s with
  | .undef => .undef
  | .defined s =>
    if _h : ∃ a ∈ s, f a = .undef then .undef
    else .defined (⋃ a ∈ s, values (f a))

noncomputable instance : Monad UndefSet where
  pure a := .defined {a}
  bind := UndefSet.bind

end Silmaril.UndefSet

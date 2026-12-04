module

public import Silmaril.Prelude.Definedness.Defs
public import Silmaril.Prelude.Freeze.Defs
public import Silmaril.Prelude.UndefSet.Defs
public import Silmaril.Prelude.UndefNSetBot.Defs

/-! # Value-level `undef` in the generic definedness and freeze vocabulary

The concrete instances that connect the tagged carriers of `Silmaril.Prelude.UndefSet` and
`Silmaril.Prelude.UndefNSetBot` to `HasDefinedness`, `HasUndef` and `Freeze`. Every instance is
on a dedicated wrapper; nothing here is generic over `Set α`, `Option` or `WithTop`/`WithBot`.

* **Definedness.** On `Undef α`, `UndefSet α`, `UndefNSet α` and `UndefNSetBot α`, `.defined _`
  is defined and `.undef` is the chosen `HasUndef` marker, the only undefined value. The safe
  set wrappers `NSet α` and `NSet' α` are all-defined. Bare `Set α` gets **no** definedness and
  no marker: an empty plain set is an ordinary (if unproductive) choice, not `undef`.
* **Freeze.** Each instance is the foundation's own operation, so `freeze x` and `x.freeze`
  agree by `rfl`:
  * `UndefSet α → Set α` is `UndefSet.freeze`;
  * `UndefNSet α → NSet' α` is `UndefNSet.freeze`, and `UndefNSet α → Set α` is
    `UndefNSet.freeze'`;
  * `UndefNSetBot α → NSet' α` is `UndefNSetBot.freeze`, and `UndefNSetBot α → Set α` is
    `UndefNSetBot.freeze'`.

  The strict conversions into `NSet α` need `Nonempty α` and stay named functions
  (`UndefNSet.freezeStrict`, `UndefNSetBot.freezeStrict`), not instances. `Undef α` has no freeze
  instance: it has no canonical value to choose for `undef`.
* **Top against bottom.** `UndefNSet.equivBot` relabels the top-tagged carrier as the
  bottom-tagged one: a bijection that preserves both strata and commutes with freeze, but is not
  monotone in either direction (`Thms`).

The laws (`FixesDefined`, `FreezesUndefTo`, `ResultDefined`, monotonicity where it holds) are in
`Silmaril.Prelude.UndefFreeze.Thms`.
-/

@[expose] public section

namespace Silmaril

universe u

variable {α : Type u}

/-! ## Definedness and the marker -/

namespace Undef

/-- An ordinary value is defined; the marker is not. -/
instance : HasDefinedness (Undef α) := ⟨fun | .defined _ => True | .undef => False⟩

instance : HasUndef (Undef α) := ⟨Undef.undef, fun h => h⟩

end Undef

namespace UndefSet

/-- An ordinary set, `∅` included, is defined; the marker is not. -/
instance : HasDefinedness (UndefSet α) := ⟨fun | .defined _ => True | .undef => False⟩

instance : HasUndef (UndefSet α) := ⟨UndefSet.undef, fun h => h⟩

end UndefSet

namespace UndefNSet

/-- An admissible set is defined; the marker is not. -/
instance : HasDefinedness (UndefNSet α) := ⟨fun | .defined _ => True | .undef => False⟩

instance : HasUndef (UndefNSet α) := ⟨UndefNSet.undef, fun h => h⟩

end UndefNSet

namespace UndefNSetBot

/-- An admissible set is defined; the marker is not. -/
instance : HasDefinedness (UndefNSetBot α) := ⟨fun | .defined _ => True | .undef => False⟩

instance : HasUndef (UndefNSetBot α) := ⟨UndefNSetBot.undef, fun h => h⟩

end UndefNSetBot

/-- A nonempty set has no undefined stratum. -/
instance NSet.instHasDefinedness : HasDefinedness (NSet α) := ⟨fun _ => True⟩

/-- An admissible set has no undefined stratum. -/
instance NSet'.instHasDefinedness : HasDefinedness (NSet' α) := ⟨fun _ => True⟩

/-! ## Freeze -/

/-- Freeze into a plain set: `UndefSet.freeze`. -/
instance UndefSet.instFreezeSet : Freeze (UndefSet α) (Set α) := ⟨UndefSet.freeze⟩

/-- Freeze into an admissible set: `UndefNSet.freeze`. -/
instance UndefNSet.instFreezeNSet' : Freeze (UndefNSet α) (NSet' α) := ⟨UndefNSet.freeze⟩

/-- Freeze into a plain set: `UndefNSet.freeze'`. -/
instance UndefNSet.instFreezeSet : Freeze (UndefNSet α) (Set α) := ⟨UndefNSet.freeze'⟩

/-- Freeze into an admissible set: `UndefNSetBot.freeze`. -/
instance UndefNSetBot.instFreezeNSet' : Freeze (UndefNSetBot α) (NSet' α) :=
  ⟨UndefNSetBot.freeze⟩

/-- Freeze into a plain set: `UndefNSetBot.freeze'`. -/
instance UndefNSetBot.instFreezeSet : Freeze (UndefNSetBot α) (Set α) := ⟨UndefNSetBot.freeze'⟩

/-! ## Top-tagged against bottom-tagged -/

/-- The same branches, read in the bottom-tagged order. -/
def UndefNSet.toBot : UndefNSet α → UndefNSetBot α
  | .defined s => .defined s
  | .undef => .undef

/-- The same branches, read in the top-tagged order. -/
def UndefNSetBot.toTop : UndefNSetBot α → UndefNSet α
  | .defined s => .defined s
  | .undef => .undef

/-- Relabel the top-tagged carrier as the bottom-tagged one. A bijection, not an order
isomorphism. -/
def UndefNSet.equivBot : UndefNSet α ≃ UndefNSetBot α where
  toFun := UndefNSet.toBot
  invFun := UndefNSetBot.toTop
  left_inv | .defined _ => rfl | .undef => rfl
  right_inv | .defined _ => rfl | .undef => rfl

end Silmaril

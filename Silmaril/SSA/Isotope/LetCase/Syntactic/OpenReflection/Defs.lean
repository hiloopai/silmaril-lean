module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.EnvSubst.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.NativeReflection.Defs

/-! # Assembling the packed environment of open syntax

The canonical packing `pack Γ t` reads every free name through a projection
path into one environment variable of type `ctxProd Γ × boundProd β`. To
read it back, the environment is rebuilt from the original names and bound
variables:

- `ctxAssembleTm Γ` is the nested pair `pair (… pair () y₁ …) y_k` of the
  context's slot names, newest on the right;
- `openAssembleTm Γ n = pair (ctxAssembleTm Γ) (boundAssembleTm n)` is the
  whole environment;
- `unpack Γ n` substitutes it for the environment variable.

The assembly is only well typed when every slot can be filled by its own
name. `NameResolved Γ` states exactly this: every slot of `Γ` is named, and its
name resolves in `Γ` to the slot's type. An anonymous slot has no name to fill
it with. A name shadowed at a different type resolves to the newer slot and so
cannot fill the older one. Shadowing at the same type is harmless. Not every
raw context is name-resolved.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic

open Silmaril.Isotope.LetCase.LocallyNameless

variable {τ Φ : Type} [TypeFormers τ] [HasTy Φ τ] {ν : Type}

/-- Every slot of `Δ` is named, and its name resolves in `Γ` to the slot's type. -/
def SlotsResolve [DecidableEq ν] (Γ : Ctx ν τ) : Ctx ν τ → Prop
  | .nil => True
  | .snoc _ none _ => False
  | .snoc Δ (some y) A => Γ.lookup y = some A ∧ SlotsResolve Γ Δ

/-- **A name-resolved context**: each slot is named and its name resolves to
that slot's type. -/
def NameResolved [DecidableEq ν] (Γ : Ctx ν τ) : Prop :=
  SlotsResolve Γ Γ

/-- The nested product type of a free context, newest slot on the right. -/
def ctxProd : Ctx ν τ → τ
  | .nil => unit
  | .snoc Γ _ A => product (ctxProd Γ) A

/-- The nested pair of the slot names of a context. An anonymous slot (never
present in a name-resolved context) is filled with `()`. -/
def ctxAssembleTm {n : Nat} : Ctx ν τ → Tm ν Φ n
  | .nil => .unit
  | .snoc Γ none _ => .pair (ctxAssembleTm Γ) .unit
  | .snoc Γ (some y) _ => .pair (ctxAssembleTm Γ) (.fv y)

/-- Closed syntax, read over any name universe. -/
def embedTm {n : Nat} (t : Tm Empty Φ n) : Tm ν Φ n :=
  substAll (fun x => x.elim) Tm.bv t

/-- The assembled open environment `pair (ctxAssembleTm Γ) (boundAssembleTm n)`. -/
def openAssembleTm (Γ : Ctx ν τ) (n : Nat) : Tm ν Φ n :=
  .pair (ctxAssembleTm Γ) (embedTm (boundAssembleTm n))

/-- **Unpacking**: substitute the assembled environment into a one-variable term. -/
def unpack (Γ : Ctx ν τ) (n : Nat) (t : Tm Empty Φ 1) : Tm ν Φ n :=
  substAll (fun x => x.elim) (fun _ => openAssembleTm Γ n) t

end Silmaril.Isotope.LetCase.Syntactic

module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Run.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Defs
public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Defs

/-! # The converse of cyclic observational soundness, pinned

`ObsRuns pe β a b A`: two LetIter terms (loops included) have equal typed
finite histories (`RawChoice.obs`, completed and pending) of their raw runs
`runTm` under the primitive `choicePrimitive pe ch` of every total choice
`ch`, at the encoding of every separated typed environment. The purity test
`pe` and the signature are fixed. Requiring the equality only at separated
environments makes the hypothesis weaker than at all encoded environments,
so reflection from `ObsRuns` is the stronger statement.

`CyclicReflection pe`: the converse of `obs_eq_of_abortEquiv` for every
exact LetIter judgment over free type codes: `ObsRuns` implies LetIter
`AbortEquiv`. It is a proposition, not a claim. See
`Observe/Reflect/Thms.lean` for what is proved about it.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal Separated)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (obs choicePrimitive encEnv)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]

/-- Equal typed finite histories of the raw runs under every total choice, at
every separated encoded environment. -/
def ObsRuns (pe : ε) {n : Nat} (β : BoundCtx (Ty α) n) (a b : ITm Empty Φ n) (A : Ty α) : Prop :=
  ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : Isotope.Semantics.BoundEnv (CVal α Φ) β, Separated ρ →
    obs A (runTm (choicePrimitive pe ch) (encEnv ρ) a) = obs A (runTm (choicePrimitive pe ch) (encEnv ρ) b)

variable (α Φ) in
/-- **The pinned converse**: equal raw observations give LetIter `AbortEquiv`,
for every exact judgment. -/
def CyclicReflection (pe : ε) : Prop :=
  ∀ {n : Nat} {β : BoundCtx (Ty α) n} {a b : ITm Empty Φ n} {A : Ty α},
    IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β a A → IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β b A →
    ObsRuns pe β a b A → LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) β a b A

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

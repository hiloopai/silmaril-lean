module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Bound.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Bound

/-! # Loop-free runs make boundedly many visible events

- `denote_bounded`: in any model whose primitives record at most one event
  per call, every outcome of a LetCase derivation's run records at most
  `opCount t` events, completed or pending.
- `mrun_bounded`, `obs_embed_bounded`: hence in every choice model, and in
  the raw typed histories `RawChoice.obs` of the embedded term under the
  primitive of a total choice, at encoded environments.
- `not_abortEquiv_embed`: a LetIter program whose raw observations, at one
  total choice and one environment, have unboundedly long histories is not
  `AbortEquiv` to the embedding of any typed LetCase term. In particular it
  has no finite-unfolding certificate in the sense of #7731
  (`abortEquiv_iff_obsRuns_of_unfold`), whose certificates are native
  equations to such embeddings. This separation goes through soundness
  (#7708).
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open Silmaril.Semantics.NondeterministicTrace
open Silmaril.Isotope.Semantics (BoundEnv FreeEnv InstructionModel ProductModel UnitModel CoproductModel EmptyModel)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (obs choicePrimitive encEnv)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

theorem denote_bounded {τ : Type} [TypeFormers τ] {Φ ν E T : Type} [HasTy Φ τ] [DecidableEq ν] (D : τ → Type)
    [ProductModel D] [UnitModel D] [CoproductModel D] [EmptyModel D]
    (M : InstructionModel D Φ (Tagged (FreeMonoid E) T)) (hM : ∀ f x, Bounded 1 (M.eval f x)) {Γ : Ctx ν τ}
    {n : Nat} {β : BoundCtx τ n} {t : LetCase.LocallyNameless.Tm ν Φ n} {A : τ}
    (d : LetCase.LocallyNameless.Derivation Φ Γ β t A) (γ : FreeEnv D Γ) (ρ : BoundEnv D β) :
    Bounded (opCount t) (d.denote D M γ ρ) :=
  denote_bounded_proof D M hM d γ ρ

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {ch : Choice α Φ}
  {n : Nat} {β : BoundCtx (Ty α) n}

theorem mrun_bounded {t : LetCase.LocallyNameless.Tm Empty Φ n} {A : Ty α}
    (d : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β t A)
    (ρ : BoundEnv (CVal α Φ) β) : Bounded (opCount t) (mrun (choiceModel pe ch) d ρ) :=
  mrun_bounded_proof d ρ

theorem obs_embed_bounded (htot : ChoiceTotal pe ch) {t : LetCase.LocallyNameless.Tm Empty Φ n} {A : Ty α}
    (d : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β t A) (ρ : BoundEnv (CVal α Φ) β) :
    ∀ o ∈ obs A (runTm (choicePrimitive pe ch) (encEnv ρ) (Morphism.CaseIter.embed t)),
      o.2.toList.length ≤ opCount t :=
  obs_embed_bounded_proof htot d ρ

/-- **Unbounded observations separate a program from every loop-free term.** -/
theorem not_abortEquiv_embed [DecidableEq α] (htot : ChoiceTotal pe ch)
    {a : ITm Empty Φ n} {A : Ty α} (da : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β a A) (ρ : BoundEnv (CVal α Φ) β)
    (hunb : ∀ N : Nat, ∃ o ∈ obs A (runTm (choicePrimitive pe ch) (encEnv ρ) a), N < o.2.toList.length)
    {u : LetCase.LocallyNameless.Tm Empty Φ n}
    (hu : LetCase.LocallyNameless.HasType Φ (Ctx.nil : Ctx Empty (Ty α)) β u A) :
    ¬ LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) β a (Morphism.CaseIter.embed u) A :=
  not_abortEquiv_embed_proof htot da ρ hunb hu

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

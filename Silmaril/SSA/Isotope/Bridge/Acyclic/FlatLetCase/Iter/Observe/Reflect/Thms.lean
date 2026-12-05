module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reflect.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Run.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Unfold.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reflect

/-! # The converse of cyclic observational soundness: an audit

The pinned converse is `CyclicReflection pe`: for a fixed purity test and
signature, `ObsRuns` (equal raw typed histories under every total choice, at
every separated encoded environment) implies LetIter `AbortEquiv`.

What is proved here:

- `obsRuns_iff_irun`: `ObsRuns` is exactly equality of the typed runs
  `irun (choiceModel pe ch)` (`irun_obs`, `outcomes_injective`). The raw
  observation records everything the typed run does, so partial observation
  of well-typed behavior is not a source of artifacts.
- `obsRuns_of_abortEquiv`: soundness (#7708), restated.
- `obsRuns_of_no_total`, `obsRuns_of_isEmpty`: the hypothesis is vacuous when
  no total choice exists, or when the environment type is empty. In the first
  case reflection fails outright when `PureInhabited` fails
  (`ReflectExample.not_cyclicReflection`).
- `abortEquiv_iff_obsRuns_of_unfold`: a positive fragment with loops. Under
  `PureInhabited pe`, two LetIter programs, each related by a native LetIter
  equation to the embedding of a LetCase term (finite-unfolding
  certificates), are `AbortEquiv` exactly when `ObsRuns`. The proof equates
  each loop's typed runs with the LetCase run of its unfolding (soundness
  and `Morphism.CaseIter.denote_derivation`), reflects with the acyclic
  separating theorem `EExpr.abortEquiv_of_choiceRuns`, and returns through
  `unfold_validAt_iff`.

Not proved: `CyclicReflection pe` under `PureInhabited pe` for loops without
such certificates. The choice models are Herbrand interpretations of the
declared-pure primitives: product-valued results are free terms
`Code.app f c`, and sum-valued tests are arbitrary but consistent functions
of their argument code. For effect-free programs `ObsRuns t spin` therefore
says that `t` diverges under every interpretation. Luckham, Park and Paterson
(*On formalised computer programs*, JCSS 4(3), 1970) show that divergence of
flowchart schemes under all interpretations is not partially decidable. The
derivations of LetIter `AbortEquiv` are recursively enumerable. So for a
signature that can encode their schemes (for example, two unary
product-valued pure primitives on an atom and one pure `unit + unit` test),
`CyclicReflection pe` is expected to be false. That argument is cited, not
formalized here, and it gives no explicit pair. Whether the converse holds
without pure sum-valued tests (`∀ f, IsPure pe f → ProdTy (instrTrg f)`) is
open.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal Separated choiceModel PureInhabited)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (obs choicePrimitive encEnv)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open Silmaril.Isotope.Semantics (BoundEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
  {n : Nat} {β : BoundCtx (Ty α) n} {a b : ITm Empty Φ n} {A : Ty α}

theorem obsRuns_iff_irun (da : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β a A)
    (db : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β b A) :
    ObsRuns pe β a b A ↔ ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β, Separated ρ →
      irun (choiceModel pe ch) da ρ = irun (choiceModel pe ch) db ρ :=
  obsRuns_iff_irun_proof da db

theorem obsRuns_of_abortEquiv [DecidableEq α] (da : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β a A)
    (db : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β b A)
    (h : LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) β a b A) : ObsRuns pe β a b A :=
  fun _ htot ρ _ => obs_eq_of_abortEquiv htot da db h ρ

/-- Vacuity: with no total choice, every pair has equal raw observations. -/
theorem obsRuns_of_no_total (h : ∀ ch : Choice α Φ, ¬ ChoiceTotal pe ch) : ObsRuns pe β a b A :=
  fun ch htot => (h ch htot).elim

/-- Vacuity: with no typed environment, every pair has equal raw observations. -/
theorem obsRuns_of_isEmpty (h : IsEmpty (BoundEnv (CVal α Φ) β)) : ObsRuns pe β a b A :=
  fun _ _ ρ => h.elim ρ

/-- **Certified loops reflect.** Programs with finite-unfolding certificates
to LetCase terms are `AbortEquiv` exactly when their raw observations agree
under every total choice, at every separated encoded environment. -/
theorem abortEquiv_iff_obsRuns_of_unfold [DecidableEq α] (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    (da : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β a A) (db : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β b A)
    {t u : LetCase.LocallyNameless.Tm Empty Φ n}
    (dt : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β t A)
    (du : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β u A)
    (ua : LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) β a (Morphism.CaseIter.embed t) A)
    (ub : LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) β b (Morphism.CaseIter.embed u) A) :
    LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) β a b A ↔ ObsRuns pe β a b A :=
  abortEquiv_iff_obsRuns_of_unfold_proof hpi da db dt du ua ub

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

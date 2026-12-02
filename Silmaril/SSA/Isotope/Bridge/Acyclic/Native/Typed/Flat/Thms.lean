module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Flat.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Thms

/-! # Ranked flat tables: operational agreement and validity at the endpoint

For typed flat tables whose entries reach only ranked rows, the two model
domains are stated separately.
- Operational (`entryEndpoint_tree`; every raw primitive interpretation, on
  erased weak trees): the compiled LetCase of the endpoint runs exactly as
  the original erased flat program, its outcome packed by exit position
  (`compileReachable_tree`).
- Categorical (`entryEndpoint_validAt_iff`; every model of the repaired class
  at `pe` with coherent region witnesses): validity of the two endpoints is
  repaired equivalence `AbortEquiv pe` (not native `Equiv`) of the compiled
  LetCase terms, under `PureInhabited pe` (`Code.endpoint_validAt_iff`).
  Soundness (`entryEndpoint_validAt_of_abortEquiv`) needs no inhabitation.

- Typed observation criterion (`entryEndpoint_validAt_iff_choiceRuns`; the
  admissible choice models of the comparator, on typed runs of the compiled
  derivations): endpoint validity is equal runs in every admissible choice
  model at every separated environment (`ChoiceRuns`), under
  `PureInhabited pe`.
- Pure-free (`entryEndpoint_valid_iff`): over the structural types without
  declared-pure primitives, the existing `Endpoint.Valid` of two flat
  entries is `AbortEquiv` of their compiled terms, at any input context.

Gap: reflection from the packed erased flat observations
(`compileReachable_tree`, raw `Primitive` interaction trees) is not proved.
The admissible choice models run in the trace monad `CObs` over carriers
`CVal α Φ : Type`, while the typed-to-raw agreement `denote_tree` is for
`Tree` models over atom carriers in `Type (w + 1)`; no adapter between the
two monads is provided. Unconstrained raw interpretations are not a model
class of `ValidAt` (they need not interpret declared-pure primitives
purely). No completeness is claimed for flat tables whose reachable rows
are cyclic: their entries do not pass `entryCheck`.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Interaction
open Morphism.CaseSSA (erase)
open LetCase.LocallyNameless (AbortEquiv)
open LetCase.Structural.Reply (Γ₀)
open LetCase.Structural.Finite.Stop.PureAtom (PureInhabited ChoiceRuns EExpr.abortEquiv_of_choiceRuns)

section Tree

universe u v w x

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {blocks exits n : Nat} {β : BoundCtx τ n} {R : Fin blocks → τ} {D : Fin exits → τ}
  {g : FiniteCFG Φ blocks exits n}

/-- **Operational agreement.** The endpoint's compiled LetCase runs as the
original erased flat program, at every raw primitive interpretation. -/
theorem entryEndpoint_tree {Events : Type w → Type w} {α : Type x} (raw : Primitive Events Φ α)
    (w : Witness g β R D) (ranked : entryCheck g = true) (env : Env α) :
    (entryEndpoint w ranked).region = (compileReachable w ranked).toSSA 0 ∧
      term raw env (erase (compileReachable w ranked).toLetCase.1) =
        (region raw env g.erase >>= fun out => pure (Region.packedExitValue out.1 out.2)) :=
  ⟨rfl, compileReachable_tree raw w ranked env⟩

end Tree

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits b₁ b₂ : Nat}
  {β : BoundCtx (Ty α) n} {D : Fin exits → Ty α}
  {g₁ : FiniteCFG Φ b₁ exits n} {g₂ : FiniteCFG Φ b₂ exits n} {R₁ : Fin b₁ → Ty α} {R₂ : Fin b₂ → Ty α}

/-- **Validity at the endpoints is repaired equivalence of the compiled
terms**, for two typed reachable-ranked tables with the same exits. -/
theorem entryEndpoint_validAt_iff (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    (w₁ : Witness g₁ β R₁ D) (r₁ : entryCheck g₁ = true) (w₂ : Witness g₂ β R₂ D) (r₂ : entryCheck g₂ = true) :
    (entryEndpoint w₁ r₁).ValidAt pe (entryEndpoint w₂ r₂) ↔
      AbortEquiv pe Γ₀ β (compileReachable w₁ r₁).toLetCase.1 (compileReachable w₂ r₂).toLetCase.1
        (Region.packedExitType (List.ofFn D)) :=
  Native.Code.endpoint_validAt_iff hpi _ _

/-- **Soundness** at any purity test, without inhabitation. -/
theorem entryEndpoint_validAt_of_abortEquiv
    (w₁ : Witness g₁ β R₁ D) (r₁ : entryCheck g₁ = true) (w₂ : Witness g₂ β R₂ D) (r₂ : entryCheck g₂ = true)
    (h : AbortEquiv pe Γ₀ β (compileReachable w₁ r₁).toLetCase.1 (compileReachable w₂ r₂).toLetCase.1
      (Region.packedExitType (List.ofFn D))) :
    (entryEndpoint w₁ r₁).ValidAt pe (entryEndpoint w₂ r₂) :=
  Native.Endpoint.validAt_of_code _ _ _ _ rfl rfl (LetCase.Structural.Finite.Stop.Pure.validAt_of_abortEquiv _ _ h)

/-- **Typed observation criterion.** Endpoint validity of two typed
reachable-ranked tables is equality of the compiled derivations' runs in
every admissible choice model at every separated environment. -/
theorem entryEndpoint_validAt_iff_choiceRuns (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    (w₁ : Witness g₁ β R₁ D) (r₁ : entryCheck g₁ = true) (w₂ : Witness g₂ β R₂ D) (r₂ : entryCheck g₂ = true) :
    (entryEndpoint w₁ r₁).ValidAt pe (entryEndpoint w₂ r₂) ↔
      ChoiceRuns pe (compileReachable w₁ r₁).toLetCase.2 (compileReachable w₂ r₂).toLetCase.2 :=
  ⟨fun h => Native.Endpoint.choiceRuns_of_validAt _ _ _ _ rfl rfl h,
    fun h => entryEndpoint_validAt_of_abortEquiv w₁ r₁ w₂ r₂ (EExpr.abortEquiv_of_choiceRuns hpi _ _ h)⟩

section PureFree

open scoped LetCase.Structural.Finite

variable {Ψ : Type} [LetCase.Structural.Finite.Signature Ψ] [HasEff Ψ ε]
  {γ : LetCase.Structural.Finite.Context n} {E : Fin exits → LetCase.Structural.Finite.Types}
  {h₁ : FiniteCFG Ψ b₁ exits n} {h₂ : FiniteCFG Ψ b₂ exits n}
  {S₁ : Fin b₁ → LetCase.Structural.Finite.Types} {S₂ : Fin b₂ → LetCase.Structural.Finite.Types}

/-- **Pure-free flat entries.** The existing `Endpoint.Valid` of two typed
reachable-ranked tables over the structural types is repaired equivalence
of their compiled terms, at any input context. -/
theorem entryEndpoint_valid_iff (none : ∀ f : Ψ, ¬ IsPure pe f)
    (w₁ : Witness h₁ γ S₁ E) (r₁ : entryCheck h₁ = true) (w₂ : Witness h₂ γ S₂ E) (r₂ : entryCheck h₂ = true) :
    (entryEndpoint w₁ r₁).Valid (entryEndpoint w₂ r₂) ↔
      AbortEquiv pe Γ₀ γ (compileReachable w₁ r₁).toLetCase.1 (compileReachable w₂ r₂).toLetCase.1
        (Region.packedExitType (List.ofFn E)) :=
  Native.Code.endpoint_valid_iff none _ _

end PureFree

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

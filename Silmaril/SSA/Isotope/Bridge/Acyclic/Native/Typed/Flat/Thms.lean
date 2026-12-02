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

No completeness is claimed for flat tables whose reachable rows are cyclic:
their entries do not pass `entryCheck`. Operational reflection from the
erased trees to validity is not claimed.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Interaction
open Morphism.CaseSSA (erase)
open LetCase.LocallyNameless (AbortEquiv)
open LetCase.Structural.Reply (Γ₀)
open LetCase.Structural.Finite.Stop.PureAtom (PureInhabited)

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

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

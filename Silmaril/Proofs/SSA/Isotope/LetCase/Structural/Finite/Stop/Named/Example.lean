module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Named.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Named.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Named.Visible.Thms

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.Named.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Stop.Example (ReplyOp)
open scoped LetSeq.StraightLine.Structural

public theorem hidden_empty_valid : NamedValid leftDerivation rightDerivation :=
  (namedValid_iff_ambient _ _).mpr
    (.equiv (empty_continuation (β := BoundCtx.nil.snoc (.base ())) (.inl .unit) (.inr .unit)))

private def env : BoundEnv (Val Unit) (BoundCtx.nil.snoc (.base ())) :=
  BoundEnv.snoc (fun i => i.elim0) (show Val Unit (.base ()) from (0 : Nat))

public theorem hidden_empty_not_abortEquiv :
    ¬ AbortEquiv false hiddenCtx .nil left right bit := by
  intro h
  have visible : LetIter.LocallyNameless.AbortEquiv false visibleCtx .nil
      (Morphism.CaseIter.embed left) (Morphism.CaseIter.embed right) bit :=
    LetIter.LocallyNameless.Intrinsic.CategoricalEquations.Named.abortEquiv_of_lookup
      (Γ := hiddenCtx) (Δ := visibleCtx) (fun x => (rfl : hiddenCtx.lookup x = visibleCtx.lookup x))
      h.toLetIter
  have closed := LetIter.Semantics.Categorical.Syntactic.NamedContext.closeTm_abortEquiv false
    (.inl .unit) (.inr .unit) visible
  let dc : Derivation ReplyOp (Γ₀ (α := Unit)) (BoundCtx.nil.snoc (.base ())) (.inl .unit) bit :=
    .inl .unit
  let ec : Derivation ReplyOp (Γ₀ (α := Unit)) (BoundCtx.nil.snoc (.base ())) (.inr .unit) bit :=
    .inr .unit
  have lc := (abortEquiv_iff_valid_general dc ec).mpr ((valid_iff_letIter dc ec).mpr closed)
  have runs := (abortEquiv_iff_prun_general dc ec).mp lc env
  have hl : prun dc env = pure (Sum.inl PUnit.unit : Val Unit bit) := by
    change (pure PUnit.unit >>= fun a => pure (Sum.inl a)) = _
    rw [pure_bind]
    rfl
  have hr : prun ec env = pure (Sum.inr PUnit.unit : Val Unit bit) := by
    change (pure PUnit.unit >>= fun a => pure (Sum.inr a)) = _
    rw [pure_bind]
    rfl
  have mine : (Except.ok (Sum.inl PUnit.unit : Val Unit bit),
      (1 : LetSeq.StraightLine.Structural.Log Unit ReplyOp)) ∈ Tagged.outcomes (prun dc env) := by
    rw [hl]
    rfl
  rw [runs, hr] at mine
  exact Sum.inl_ne_inr (Except.ok.inj (Prod.mk.inj mine).1)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.Named.Example.ExampleProofs

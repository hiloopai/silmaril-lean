module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeadReply.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeadReply

/-! # Proofs for a request whose reply never arrives -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeadReply.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Pure Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := HaltOp) false := fun _ hf => by cases hf

theorem input_separated : ∃ ρ : BoundEnv (CVal Unit HaltOp) oneAtom, Separated ρ :=
  ⟨BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit HaltOp (.base ())),
    fun i j _ _ _ _ _ => Subsingleton.elim i j⟩

private theorem effectful (f : HaltOp) : ¬ IsPure (false : Bool) f := fun h => by cases h

theorem haltRelay_effectful : haltRelaySpine.Effectful (false : Bool) :=
  ⟨effectful _, effectful _, effectful _, trivial⟩

theorem haltOnly_effectful : haltOnlySpine.Effectful (false : Bool) :=
  ⟨effectful _, effectful _, trivial⟩

theorem haltInput_effectful : haltInputSpine.Effectful (false : Bool) :=
  ⟨effectful _, effectful _, trivial⟩

/-- After the shared `halt(r₀)`, the suffixes `relay(r₀)` and nothing are
natively equal: the reply context is dead. -/
theorem dead_equiv :
    AbortEquiv false Γ₀ oneAtom (haltRelay.term oneAtom (.id _) .unit)
      (haltOnly.term oneAtom (.id _) .unit) .unit := by
  let afterHalt : BoundCtx (Ty Unit) 3 := (oneAtom.snoc (.base ())).snoc .empty
  have dead : AbortEquiv false Γ₀ afterHalt (.let₁ (.op HaltOp.relay (.bv 1)) .unit) .unit .unit :=
    DeadReplyProofs.dead_collapse (fun ρ => nomatch (ρ 0 : CVal Unit HaltOp .empty))
      (.let₁ (.op (f := HaltOp.relay) (varDerivation (Δ := afterHalt) 1 rfl)) .unit) .unit
  exact ReplyQueryProofs.request_congr (Φ := HaltOp) (g := HaltOp.ask) (.unit : Symbol oneAtom _)
    (ReplyQueryProofs.request_congr (Φ := HaltOp) (g := HaltOp.halt)
      (.var 0 () rfl : Symbol (oneAtom.snoc (.base ())) _) dead)

/-- Changing the argument of the last observable request still separates:
`halt(r₀)` against `halt(x)`. -/
theorem dead_arg_ne :
    ¬ ValidAt false (haltRelay.derivation oneAtom (.id _) (.unit (Φ := HaltOp)))
      (haltInput.derivation oneAtom (.id _) (.unit (Φ := HaltOp))) := by
  intro h
  have hag := DeadReplyProofs.agree_of_validAt pureSum input_separated haltRelay_effectful
    haltInput_effectful haltRelay haltInput (fun _ hx => nomatch hx) (fun _ hx => nomatch hx)
    _ _ .unit trivial .unit trivial h
  cases hag with
  | dead empty => exact empty.false (Code.input 0 : Code HaltOp)
  | step hrest => cases hrest

/-- With an empty input slot, a program issuing `ask()` and a program issuing
nothing are natively equal. -/
theorem initial_dead :
    AbortEquiv false Γ₀ deadInput (askDead.term deadInput (.id _) .unit)
      (noneDead.term deadInput (.id _) .unit) .unit :=
  DeadReplyProofs.dead_collapse (fun ρ => nomatch (ρ 0 : CVal Unit HaltOp .empty))
    (askDead.derivation deadInput (.id _) .unit) (noneDead.derivation deadInput (.id _) .unit)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeadReply.Example.ExampleProofs

module

public import Silmaril.SSA.ImplementationReset.Defs
public import Silmaril.SSA.ImplementationReset.Recovery.Thms
import Silmaril.Proofs.SSA.ImplementationReset.Composition
import Silmaril.Proofs.SSA.ImplementationReset.Reader
import Silmaril.Proofs.SSA.ImplementationReset.Typing

/-! Counterexample to unrestricted H2 up to representation havoc.
See Neel Krishnaswami, *ssa-v2*, notes/lab-assertions-theory.md §7.1. -/

public section

namespace SSA.Ref.ImplementationReset

open SSA.Std RepresentationHavoc RepresentationHavoc.Cache

variable {Γ : Ctx sig} {l : sig.LTy}

theorem hidden_equation :
    Der (theory true) effects (.eqReg middle (left.ssubst reset) (right.ssubst reset) start) :=
  Proofs.hidden_equation

/-- Every source axiom is derivable after a precise representation reset. -/
theorem axiom_image {L P} {r s : RTm M Γ l .reg} (h : (theory false).ax L r s P) :
    ∃ D : LTyR M Γ l, RepresentationHavoc.Precise D ∧
      Der (theory true) effects (.eqReg L (r.ssubst (eta D)) (s.ssubst (eta D)) P) :=
  Proofs.axiom_image h

/-- All other morphism obligations hold with the identity on primitive
contracts, assertions, syntax and effects. -/
theorem remaining_rules :
    ImplementationMaps.Rules (ImplementationMaps.Effects.identity (fun _ => none) effects)
      (Recovery.withoutAxioms (theory false)) (theory true) :=
  Proofs.remaining_rules

/-- The hidden equation is available with any arguments and any frame. -/
theorem axiom_instances {Δ} (σ : Subst inputs Δ) (Z : Assn M Δ) :
    Der (theory true) effects (.eqReg ((middle.substS σ).star Z)
      ((left.subst σ).ssubst (reset.subst σ)) ((right.subst σ).ssubst (reset.subst σ))
      ((start.substS σ).star Z)) :=
  Proofs.axiom_instances σ Z

theorem endpoints (hide : Bool) :
    Der (theory hide) effects (.reg .tot middle left start Fx.none) ∧
    Der (theory hide) effects (.reg .tot middle right start Fx.none) :=
  Proofs.endpoints hide

theorem reader_typed (hide : Bool) : Der (theory hide) effects (.lab .tot finish reader middle) :=
  Proofs.reader_typed hide

/-- Applies at both the intermediate and final postcondition. -/
theorem reset_typed (hide : Bool) (P : Assn M (.base .val :: inputs)) :
    let L := represented (.arr _ P Fx.none) (layout slot)
    Der (theory hide) effects (.lab .part L reset L) :=
  Proofs.reset_typed hide P

/-- The reader is typed using only the ordinary heap rules. The source
derivation uses the single raw axiom and stoup-let congruence. -/
theorem source_derivation :
    Der (theory false) effects (.eqReg finish (.slet reader left) (.slet reader right) start) :=
  Proofs.source_derivation

theorem target_valid {j : Judg M effects} (d : Der (theory true) effects j) : j.Valid :=
  Proofs.target_valid d

/-- The same reset on both sides, now at the final exit, preserves the
different values already read from the private cell. -/
theorem distinguished : ¬ AgreeReg ((RTm.slet reader left).ssubst reset)
    ((RTm.slet reader right).ssubst reset) start :=
  Proofs.distinguished

theorem not_derivable : ¬ Der (theory true) effects
    (.eqReg finish ((RTm.slet reader left).ssubst reset) ((RTm.slet reader right).ssubst reset) start) :=
  fun h => distinguished (target_valid h).2.2

/-- The raw axiom itself cannot be recovered at this postcondition. -/
theorem no_recovery : ¬ Recovery.Recoverable (theory true) effects middle left right start :=
  fun w => Cache.counterexample (target_valid (Recovery.cancel w)).2.2

/-- Failure of stoup-let congruence modulo the reset within a single
sound theory, with all three programs totally typed. -/
theorem not_congruent :
    ¬ (∀ (r s : Reg) (c : RTm M inputs result (.lab result)),
      Der (theory true) effects (.reg .tot middle r start Fx.none) →
      Der (theory true) effects (.reg .tot middle s start Fx.none) →
      Der (theory true) effects (.lab .tot finish c middle) →
      Der (theory true) effects (.eqReg middle (r.ssubst reset) (s.ssubst reset) start) →
      Der (theory true) effects
        (.eqReg finish ((RTm.slet c r).ssubst reset) ((RTm.slet c s).ssubst reset) start)) :=
  fun h => not_derivable (h left right reader (endpoints true).1 (endpoints true).2
    (reader_typed true) hidden_equation)

end SSA.Ref.ImplementationReset

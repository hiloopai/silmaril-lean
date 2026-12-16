module

public import Silmaril.SSA.ImplementationReset.Defs
public import Silmaril.SSA.ImplementationReset.Recovery.Thms
import Silmaril.Proofs.SSA.ImplementationReset.Composition
import Silmaril.Proofs.SSA.ImplementationReset.Reader

/-! Counterexample to unrestricted H2 up to representation havoc.
See Neel Krishnaswami, *ssa-v2*, notes/lab-assertions-theory.md §7.1. -/

public section

namespace SSA.Ref.ImplementationReset

open SSA.Std RepresentationHavoc RepresentationHavoc.Cache

variable {Γ : Ctx sig} {l : sig.LTy}

/-- Every source axiom is derivable after a precise representation reset. -/
theorem axiom_image {L P} {r s : RTm M Γ l .reg} (h : (theory false).ax L r s P) :
    ∃ D : LTyR M Γ l, RepresentationHavoc.Precise D ∧
      Der (theory true) effects (.eqReg L (r.ssubst (eta D)) (s.ssubst (eta D)) P) :=
  Proofs.axiom_image h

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

end SSA.Ref.ImplementationReset

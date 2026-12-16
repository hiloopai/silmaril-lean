module

public import Silmaril.SSA.KrishnaswamiValidity.Std.Eff.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Eff.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA.Std.Graded

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_eff_actValid : (eff 𝔸).ActValid where
  ro_act f _ h := by
    cases f with
    | read => exact readOnly_readD16
    | write => exact h.elim
    | alloc => exact h.elim
    | free => exact h.elim
    | flip => exact h.elim
  det_act f _ h := by
    cases f with
    | read => exact deterministic_readD16
    | write => exact deterministic_writeD16
    | alloc => exact deterministic_allocD16
    | free => exact deterministic_freeD16
    | flip => exact h.elim

end SSA.Std.Graded

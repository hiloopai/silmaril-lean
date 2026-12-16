module

public import Silmaril.SSA.KrishnaswamiSyntax.Std.Eff.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Eff.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

namespace SC.Std

open _root_.SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable (𝔸) in
theorem proof_eff_actValid : (eff 𝔸).ActValid where
  ro_act f _ h := by
    cases f with
    | read => exact readOnly_read
    | write => exact h.elim
    | alloc => exact h.elim
    | free => exact h.elim
    | flip => exact h.elim
  det_act f _ h := by
    cases f with
    | read => exact deterministic_read
    | write => exact deterministic_write
    | alloc => exact deterministic_alloc
    | free => exact deterministic_free
    | flip => exact h.elim

end SC.Std

end SSA.Interpreted

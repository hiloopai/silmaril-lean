module

public import Silmaril.SSA.KrishnaswamiStep2.Std.Eff.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Eff.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Vff77e904

open Nom SepAlg

namespace SC.Std

open _root_.SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable (𝔸) in
theorem proof_eff_actValid : (eff 𝔸).ActValid where
  ro_act f _ h := by
    cases f with
    | read => exact Designated.SC.Std.readOnly_read
    | write => exact h.elim
    | alloc => exact h.elim
    | free => exact h.elim
    | flip => exact h.elim
  det_act f _ h := by
    cases f with
    | read => exact Designated.SC.Std.deterministic_read
    | write => exact Designated.SC.Std.deterministic_write
    | alloc => exact Designated.SC.Std.deterministic_alloc
    | free => exact Designated.SC.Std.deterministic_free
    | flip => exact h.elim

end SC.Std

end SSA.Vff77e904

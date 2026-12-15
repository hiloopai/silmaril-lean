module

public import Silmaril.SSA.Krishnaswami.Std.Eff.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Eff.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_actFx_ro (f : SEOp) (h : (actFx f).has .ro) : (model 𝔸).ReadOnly f := by
  cases f with
  | read => exact readOnly_read
  | write => exact h.elim
  | alloc => exact h.elim
  | free => exact h.elim
  | ch => exact h.elim

theorem proof_actFx_det (f : SEOp) (h : (actFx f).has .det) : (model 𝔸).Deterministic f := by
  cases f with
  | read => exact deterministic_read
  | write => exact deterministic_write
  | alloc => exact deterministic_alloc
  | free => exact deterministic_free
  | ch => exact h.elim

end Std

end SSA

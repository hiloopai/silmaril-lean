module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Std.EqPoolHolesRuns.Thms
public import Silmaril.SSA.KrishnaswamiSharedRuns.Std.EqExample.Thms

/-!
# Standard SC contextual equality at the reduced rule set

Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/EqPoolHolesRuns.lean`,
revision `159258dd064e7c4fbffc2023d795a84327b6c3e7`, unchanged at
`014e1d3abdbd796da37553646f2c993516745ff8`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.V014e1d3a.SC.Std

open SSA.Designated.Ref SSA.Designated.SC SSA.Designated.SC.Std

-- These three statements and their premises are unchanged.
export SSA.V4b3f8f5b.SC.Std (prog3_ctxEqR_order)

namespace CEq
export SSA.V4b3f8f5b.SC.Std.CEq (ctxEqR_std_order ctxEqR_std_order_laws)
end CEq

/-- Allocating, reading and freeing a cell holding seven is contextually
equal on runs to returning seven. The derivation excludes all three rules
checked by `CEq.ctxEqR_std_order_laws`. -/
theorem prog3_ctxEqR_order_laws {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model 𝔸).Mt (thr 𝔸).sem
      (regTy lty7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)) ∅ (regFill prog3) (regFill exit7) :=
  CEq.ctxEqR_std_order_laws (R := fun _ => SSA.Ref.CRuleD16.NoDetRo) (fun _ h => absurd rfl h.1.2.1)
    (fun _ h => absurd rfl h.1.2.2) (fun _ h => absurd rfl h.2) (prog3_eq_noRo false)

end SSA.V014e1d3a.SC.Std

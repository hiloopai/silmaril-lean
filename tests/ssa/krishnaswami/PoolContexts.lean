module

import Silmaril.SSA.KrishnaswamiPoolContexts.RA.Atomic.StageExample.Thms
import Silmaril.SSA.KrishnaswamiPoolContexts.Std.EqPoolHolesR.Thms

/-!
Clients of Neel Krishnaswami's typed atomic program and contextual SC equations.
See `docs/ssa/ssa-v2/krishnaswami-pool-contexts.md`.
-/

namespace SSA.Designated.RAV.Atomic
open _root_.SSA.RAV _root_.SSA.RAV.Atomic
open scoped ProdAlg

-- Every exit on the failure branch reports 1. No assumption on the starting memory or view.
example {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {m m' : Mem 𝔸} {V V' : RA.View 𝔸}
    {B : Finset 𝔸} {v : Val 𝔸}
    (h : RPoolExitsV (machW 𝔸 (Counting.IFam 𝔸))
      (St.init (Tree.forget ((casOnce (𝔸 := 𝔸)).den PUnit.unit)), Views.init V)
      m B (Sum.inl v) V' m') : v = .num 1 := by
  rcases (casOnce_returns m V).2 B (Sum.inl v) V' m' h with hs | hf
  · cases hs
  · exact Sum.inl.inj hf

end SSA.Designated.RAV.Atomic

namespace SSA.Designated.SC.Std
open SSA.Designated.Ref

-- The optimized program may also be replaced by the original in any admissible context.
example {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] :
    Pool.Fill.CtxEqR (model 𝔸).Mt (thr 𝔸).sem (regTy lty7 (Ref.obsA (thr 𝔸) [] ⊤ ∅)) ∅
      (regFill exit7) (regFill (prog3 (𝔸 := 𝔸))) := by
  obtain ⟨hr, hr', heq⟩ := prog3_ctxEqR (𝔸 := 𝔸)
  exact ⟨hr', hr, fun X _ Φ Q D h g w hΦ hs hh hg hj => (heq X Φ Q D h g w hΦ hs hh hg hj).symm⟩

end SSA.Designated.SC.Std

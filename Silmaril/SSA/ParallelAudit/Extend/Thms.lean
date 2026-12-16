module

public import Silmaril.SSA.ParallelAudit.Extend.Defs
import Silmaril.Proofs.SSA.ParallelAudit.Extend

/-! New proofs of the extension claim in **Neel Krishnaswami**'s
`lab-assertions-par.md` §10.1. -/

public section

namespace SSA.ExecGhost

open Nom Machine

variable {𝔸 W : Type} {S : ActSig} [DecidableEq 𝔸] [Infinite 𝔸]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- No new blocked action (I0). -/
theorem choice_progress (h : ∀ a w, M.step a w ≠ some ∅) :
    ∀ a w, (choiceMachine M).step a w ≠ some ∅ :=
  ParallelProofs.choice_progress h

/-- No new free name (I8). -/
theorem choice_noInvent (h : M.NoInvent) : (choiceMachine M).NoInvent :=
  ParallelProofs.choice_noInvent h

/-- Exact framing on all actions is preserved (I9). -/
theorem choice_localAct (h : ∀ a, M.LocalAct a) : ∀ a, (choiceMachine M).LocalAct a :=
  ParallelProofs.choice_localAct h

end SSA.ExecGhost

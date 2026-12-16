module

public import Silmaril.SSA.Krishnaswami.Run.Div.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostAlong.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Embed.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Pool.Thms
import Silmaril.Proofs.SSA.ParallelAudit.Divergence

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/lab-assertions-threads.md` §§10.5, 10.8.
New Silmaril proofs for a diverging thread and closed scheduler observations.
See NOTICES/KrishnaswamiSSA for provenance. -/

public section

universe u

namespace SSA.Machine

open Nom
open scoped Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {M : Machine 𝔸 S W} {w : W}
  {σ : St 𝔸 S X} {i : Thr 𝔸} {c : Tree S.R Y} {D : Finset 𝔸}

/-- The exact condition for discarding a sequential prefix before bottom.
A fault overrides divergence. A path that blocks contributes no outcome. -/
theorem out_then_bot_iff (hE : M.Equivariant) (hc : Supports (↑D : Set 𝔸) c) :
    M.out (c.bind fun _ => (⊥ : Tree S.R X)) w = M.out (⊥ : Tree S.R X) w ↔
      ¬ M.Faults c w ∧ (M.Diverges c w ∨ ∃ o, M.ExitsTo c w o) :=
  ParallelProofs.out_then_bot_iff hE hc

/-- An active base thread can diverge on its own schedule. Its fresh names
can be chosen to avoid the entire pool at each step. -/
theorem poolDiverges_of_thr (hE : M.Equivariant) (hI : M.NoInvent)
    {d : Tree S.R X} (ht : σ.tree i = some (Tree.thr d))
    (hd : M.Diverges d w) : M.PoolDiverges σ w :=
  ParallelProofs.poolDiverges_of_thr hE hI ht hd

omit [Nominal 𝔸 Y] in
/-- An active base prefix ending in bottom prevents every pool exit,
even if detached. The prefix itself may block or fault. -/
theorem not_poolExits_then_bot (ht : σ.tree i = some (Tree.thr (c.bind fun _ => (⊥ : Tree S.R X))))
    {B : Finset 𝔸} {x : X} {v : W} : ¬ M.PoolExits σ w B x v :=
  ParallelProofs.not_poolExits_then_bot ht

/-- At a fault-free pool with an active base prefix followed by bottom,
one possible exit or divergent run of the prefix suffices. Other threads
and blocked executions need no progress hypothesis. -/
theorem out_run_then_bot (hE : M.Equivariant) (hI : M.NoInvent)
    (ht : σ.tree i = some (Tree.thr (c.bind fun _ => (⊥ : Tree S.R X))))
    (nf : ¬ M.PoolFaults σ w) (hd : M.Diverges c w ∨ ∃ o, M.ExitsTo c w o) :
    M.withSched.out (run σ) w = some {none} :=
  ParallelProofs.out_run_then_bot hE hI ht nf hd

/-- In a fault-free pool one active bottom thread suffices for divergence
to be the only scheduler outcome. -/
theorem out_run_bot (hE : M.Equivariant) (ht : σ.tree i = some ⊥) (nf : ¬ M.PoolFaults σ w) :
    M.withSched.out (run σ) w = some {none} :=
  ParallelProofs.out_run_bot hE ht nf

/-- The exhale example of §10.5, in any fault-free pool where the thread
is active. Absence of faults implies both determinacy and an outcome
for the exhale. This observation forgets the released resource. -/
theorem out_run_exhale_bot {Srt : Type u} {El : Srt → Type u} [∀ t, Nominal 𝔸 (El t)] {t : Srt}
    {F : Fam 𝔸 (El t) W} {τ : St 𝔸 (ghostSig 𝔸 S El W) X}
    (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (ht : τ.tree i = some (Tree.thr ((exhaleT S t F).bind fun _ => ⊥)))
    (nf : ¬ (M.withGhostT El).PoolFaults τ w) :
    (M.withGhostT El).withSched.out (run τ) w = some {none} :=
  ParallelProofs.out_run_exhale_bot hE hI hW ht nf

end SSA.Machine

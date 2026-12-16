module

public import Silmaril.SSA.KrishnaswamiB387.RA.SchedNom.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Sched.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SchedNom.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace RAV

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem : Type} [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {X : Type} [Nominal 𝔸 X]

variable (MR) in
/-- A run of the RA pool that exits, with the view of the main thread at the exit and the number
of its steps. -/
inductive RPoolExitsN9BA : ℕ → St 𝔸 S X × Views 𝔸 → Mem → Finset 𝔸 → X → RA.View 𝔸 → Mem → Prop
  | done {c : St 𝔸 S X × Views 𝔸} {m : Mem} {x : X} :
      c.1.Done x → RPoolExitsN9BA 0 c m ∅ x (c.2.view Thr.main) m
  | step {n : ℕ} {c c' : St 𝔸 S X × Views 𝔸} {m m' m'' : Mem} {B B' : Finset 𝔸} {x : X}
      {V : RA.View 𝔸} :
      RPoolStep MR c m B c' m' → RPoolExitsN9BA n c' m' B' x V m'' →
      RPoolExitsN9BA (n + 1) c m (B ∪ B') x V m''

variable (MR) in
/-- Some run of the RA pool of `n` steps reaches a configuration that is stuck. -/
def RPoolDeadlocksIn : ℕ → St 𝔸 S X × Views 𝔸 → Mem → Prop
  | 0, c, m => RPoolStuck9BA MR c m
  | n + 1, c, m => ∃ B c' m', RPoolStep MR c m B c' m' ∧ RPoolDeadlocksIn n c' m'

end RAV

end SSA

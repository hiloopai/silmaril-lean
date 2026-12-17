module

public import Silmaril.SSA.KrishnaswamiHereditaryEnd.Thread.PoolTotClDead.Defs
import Silmaril.Proofs.SSA.KrishnaswamiHereditaryEnd.Thread.PoolTotClDead

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTotClDead.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {Rk : 𝔸 → Ordinal.{u}} {g z : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A run token has no held cell. -/
theorem noHeld_optTok (t : 𝔸) (o : Option Fml) : NoHeld (optTok W t o) :=
  proof_noHeld_optTok t o

/-- **No held cell outside the threads.**  In a pool with the invariant, beside a part of the
environment with no held cell, the part of a slot that is not a thread has no held cell. -/
theorem GoodCl.noHeld_slot (hG : GoodCl M sem lvl D σ Rk) (hg : NoHeld g) (i : Slot 𝔸)
    (hi : ∀ t, i ≠ Slot.thr t) : NoHeld (σ.part g i) :=
  GoodCl.proof_noHeld_slot hG hg i hi

/-- **(K6), at the pool.**  In a pool with the invariant that fits, beside a part of the
environment with no held cell, a thread that waits and has one unfolding of the total relation
waits for something whose level is below its level and below every level of its lockset. -/
theorem GoodCl.waits (hG : GoodCl M sem lvl D σ Rk) (hg : NoHeld g) (hF : FitsAt sem σ g z)
    {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {R : SafeRelDT 𝔸 S W Fml X}
    {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D₀ : Finset 𝔸} {m : WithTop ℕ} {O : Finset ℕ}
    (ht : σ.pool.val t = some (c, p)) (hw : Waits M D σ z c)
    (hc : M.SafeDTFRev True sem lvl R Q Sp D₀ c p m O) :
    ∃ n, Below n m O ∧ Awaited lvl σ n :=
  GoodCl.proof_waits hG hg hF ht hw hc

/-- **(K7), at the pool: no deadlock.**  A pool with the invariant that fits, beside a part of the
environment with no held cell, with a thread and no fault, each of whose threads has one
unfolding of the total relation with its level and lockset, is not dead beside an environment
that has that part: some thread has a step.  If none had, the levels of what the threads wait
for would go down for ever. -/
theorem GoodCl.not_dead {E : SSA.Pool.Env 𝔸 W Fml X} {q : E.Q} (hG : GoodCl M sem lvl D σ Rk)
    (hg : NoHeld (E.part q)) (hF : FitsAt sem σ (E.part q) z) (hn : ¬ LFault M sem D σ)
    (hstep : ∀ t c p, σ.pool.val t = some (c, p) →
      ∃ (R : SafeRelDT 𝔸 S W Fml X) (Q : PostT 𝔸 W Fml X) (Sp : PostP 𝔸 W Fml) (D₀ : Finset 𝔸)
        (m : WithTop ℕ) (O : Finset ℕ), M.SafeDTFRev True sem lvl R Q Sp D₀ c p m O ∧
          HeldInv lvl p O ∧ ThrPost sem lvl (σ.tok.val t) Q Sp m)
    (hne : σ.pool.dom ≠ ∅) : ¬ (sys M sem E).Dead (D, σ, q) :=
  GoodCl.proof_not_dead hG hg hF hn hstep hne

end SC.Pool

end SSA

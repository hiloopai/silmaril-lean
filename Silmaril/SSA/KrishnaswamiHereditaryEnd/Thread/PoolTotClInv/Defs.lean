module

public import Silmaril.SSA.KrishnaswamiTotalClosures.Thread.PoolTotBelow.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Held.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTotClInv.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- The postconditions and the level of a thread, by its run token `o`.  At `ret` the lockset is
empty and the thread has no run token.  At `stop` the lockset is empty, the thread has a run token
and its part is in the formula of the token.  The level of a thread with the token `run(t, Qf)` is
`lvl Qf`. -/
structure ThrPost (sem : Fml → Set (Part 𝔸 W Fml)) (lvl : Fml → ℕ) (o : Option Fml)
    (Q : PostT 𝔸 W Fml X) (Sp : PostP 𝔸 W Fml) (m : WithTop ℕ) : Prop where
  /-- at `ret` -/
  ret : ∀ O D y, y ∈ Q O D → O = ∅ ∧ o = none
  /-- at `stop` -/
  stop : ∀ O D r, r ∈ Sp O D → O = ∅ ∧ ∃ Qf, o = some Qf ∧ r ∈ sem Qf
  /-- the level -/
  level : ∀ Qf, o = some Qf → m = (lvl Qf : WithTop ℕ)

/-- The tree `c` is at the stage `α` of (T⇓) with the part `p`, knowing some of the names `D`, for
postconditions and a level that the run token `o` allows, at a lockset that has the levels of the
held cells of `p`. -/
def ClAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (lvl : Fml → ℕ) (D : Finset 𝔸)
    (o : Option Fml) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) (α : Ordinal.{u}) :
    Prop :=
  ∃ (Q : PostT 𝔸 W Fml X) (Sp : PostP 𝔸 W Fml) (D₀ : Finset 𝔸) (m : WithTop ℕ) (O : Finset ℕ),
    D₀ ⊆ D ∧ TotClO M sem lvl α Q Sp D₀ c p m O ∧ HeldInv lvl p O ∧ ThrPost sem lvl o Q Sp m

/-- **The invariant of a pool whose threads are in (T⇓).** -/
structure GoodCl (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (lvl : Fml → ℕ)
    (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (Rk : 𝔸 → Ordinal.{u}) : Prop where
  /-- each thread is at its stage -/
  thr : ∀ t c p, σ.pool.val t = some (c, p) → ClAt M sem lvl D (σ.tok.val t) c p (Rk t)
  /-- a thread that the table has running is in the pool, with its run token -/
  run : ∀ a Q, σ.th.val a = some (Q, .running) → a ∈ σ.pool.dom ∧ σ.tok.val a = some Q
  /-- what a free lock keeps has no held cell -/
  free : ∀ ℓ R r, σ.lk.val ℓ = some (R, .free r) → NoHeld r
  /-- what a stopped thread left has no held cell -/
  stopped : ∀ a Q r, σ.th.val a = some (Q, .stopped r) → NoHeld r
  /-- the part of a result has no held cell -/
  out : ∀ t x r, σ.out.val t = some (x, r) → NoHeld r
  /-- the rest has no held cell -/
  rest : NoHeld σ.rest

end SC.Pool

end SSA

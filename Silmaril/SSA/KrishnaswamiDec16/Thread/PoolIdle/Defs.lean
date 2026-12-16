module

public import Silmaril.SSA.Krishnaswami.Thread.PoolNomBeside.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Run.SysFirst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolIdle.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# A pool beside a pool that does not run (theorems.md (A6), for a pool)

The pool `σ` beside `E` is a pool `σ₁` beside `E` with a pool `σ₂` (`Thread/PoolBeside.lean`).  Here `σ₂` does not
run: the steps are those of `σ₁`, and the moves are those of `E`.  This is the system of `σ₁` beside
an environment, `E.idle S sem`, and it has names if `E` has.  A run of `σ` in which the threads of `σ₂` take
no step is a run of it.

* `Env.idle S sem E`: `E` with a pool beside it that does not run.  `sys_idle`: the system of a pool beside
  it is `(W3 M sem E).alone`.  `Env.Named.idle`: it has names.
* `Split.start_right`: a pool is the rest of it, with the table, and one of its threads with its
  run token, side by side.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-- The environment `E` with a pool beside it that does not run.  A state has the pool, the product
of its parts with the part of `E`, and the state of `E`.  The moves are those of `E`. -/
def Env.idle (S : ActSig.{u}) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) :
    Env 𝔸 W Fml X where
  Q := Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q
  part x := x.2.1
  move x B N l acc x' := BsEnv sem E x B N l acc x'

instance Env.idleMulAction (S : ActSig.{u}) [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] :
    MulAction (FinPerm 𝔸) (E.idle S sem).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q))

end Pool

end SSA

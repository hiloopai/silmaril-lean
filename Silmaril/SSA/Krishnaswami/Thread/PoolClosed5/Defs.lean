module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed4.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed5.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Closed programs (4.8, Proposition 4; (P5) of notes/concurrent/theorems.md)

A closed program is run by the scheduler, and it is run as a pool with its parts beside a part `g`
of the environment that does not move.  The two have the same outcomes, and one diverges exactly
if the other does.

* `Cfg.closed t₀ c k`: the pool of the one thread `t₀`, with the tree `c` and the part `k`, an empty
  table, nothing in the outbox and nothing in the rest.  `fitsAt_closed`: it fits `g`, with the whole
  `k · g`, if `k · g` has no token.
* `Rel.init`: it is related to the first state of the scheduler, if `c` is safe with `k`.
* `exitsTo_closed_iff`: the outcomes of the runs of the scheduler that exit are those of the runs of
  the pool beside `g` that end with no thread, and with the result of the main thread in the
  outbox.  The state at the end is the whole of the pool.
* `diverges_closed_iff`: a run of the scheduler diverges exactly if the pool beside `g` goes on for
  ever, or comes to a pool with a thread at `⊥`.

The id `t₀` of the main thread is a name known: the names that a step of the pool makes avoid it.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- The pool of a closed program: the one thread `t₀`, with the tree `c` and the part `k`, an empty
table, nothing in the outbox, and nothing in the rest. -/
def Cfg.closed (t₀ : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (k : Part 𝔸 W Fml) :
    Cfg 𝔸 S W Fml X :=
  ⟨⟨FMap.empty, FMap.empty⟩, FMap.single t₀ (c, k), FMap.empty, FMap.empty, emp⟩

end Pool

end SSA

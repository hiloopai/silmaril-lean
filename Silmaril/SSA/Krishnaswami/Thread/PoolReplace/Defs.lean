module

public import Silmaril.SSA.Krishnaswami.Thread.PoolNomBeside.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolFrameRun.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolRename.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolReplace.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# One thread replaced (lab-assertions-monad.md 4.6, Lemma 3)

"If `c ≤ c'` at `p`, and `π` is a good pool with `t ↦ (c, p)`, then what `π` shows, `π[t ↦ c']` shows."

The pool `π` beside `E` is the pool `{t ↦ c}` beside `E` with the other threads of `π` (`split_sim`).  The order
gives the run of `{t ↦ c'}` beside that environment, and that run is a run of `π[t ↦ c']` (`merge_sim`).

* `reach_beside_iff`, `div_beside_iff`, `inf_beside_iff`: the runs of a pool beside `E.beside M sem F` in
  the terms of `W3 M sem E`.
* `replace_start`: a pool that fits is one of its threads and the rest of it, side by side; so is
  the pool with another tree for that thread, which fits.
* `replace_reach`, `replace_ends`, `replace_infs`: the finite runs and the infinite runs.
* `replace_div`: divergence, at the states of `E` in `F`, from which `E` has no move, when no move of `E` is
  marked.  A divergence of `π` after a run is a divergence of `{t ↦ c}`, or a thread beside it at `⊥`, or
  infinitely many steps of the threads beside it.  In the last case those steps are marked
  moves of the environment of `{t ↦ c}`: its run is infinite, so that of `{t ↦ c'}` is, and it has infinitely
  many of them at the states in `F`, from which they are the only moves: that is a divergence
  of `π[t ↦ c']`.
* `Env.halt E H`: `E`, which may halt when it comes to a state in `H`, with no move marked.  `halt_reach`,
  `halt_div`, `halt_sim`: a run of a pool beside `E` to a state in `H` and a divergence there are those beside
  `E.halt H`, and the runs beside `E.halt H` are runs beside `E`.  `Env.Named.halt`: it has names, if the
  permutations that fix them keep `H`.
* `LeS.replace`: **(P3).**  `Le.replace`: for a thread that does not stop.  The environment has names, and
  the names of the state are known (`Known`).  For `DivAt` at `q'`, the environment halts at the states
  that are `q'` renamed by a permutation that fixes the names known, and the run of the pool with
  `c'` is renamed back (`DivAt.rename`).
* `Good.setThr`, `EquivS.replace`, `Equiv.replace`: the pool with `c'` is good, and (P3) for `≃`.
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

/-! ## An environment that may halt -/

/-- The environment `E`, which may halt when it comes to a state in `H`: a state has a bit, a move is
from a state with the bit `false`, and the bit of the state after is `true` only at a state in `H`.
No move is marked. -/
def Env.halt (E : Env 𝔸 W Fml X) (H : E.Q → Prop) : Env 𝔸 W Fml X where
  Q := E.Q × Bool
  part x := E.part x.1
  move x B N l acc x' :=
    x.2 = false ∧ acc = false ∧ (∃ acc₀, E.move x.1 B N l acc₀ x'.1) ∧ (x'.2 = true → H x'.1)

/-- The permutations act on the states of `E.halt H`, and keep the bit. -/
instance Env.haltMulAction (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (H : E.Q → Prop) :
    MulAction (FinPerm 𝔸) (E.halt H).Q where
  smul π x := (π • x.1, x.2)
  one_smul x := Prod.ext (one_smul _ x.1) rfl
  mul_smul π ρ x := Prod.ext (mul_smul π ρ x.1) rfl

end Pool

end SSA

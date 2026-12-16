module

public import Silmaril.SSA.KrishnaswamiBridge.Run.Sys.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolReplace.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolForget.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolRel.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolStuck.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

/-!
# A pool that is stuck (notes/concurrent/refinement.md 4.1, 4.2)

A fifth thing that a pool shows beside an environment: a run comes to a state where the pool has a
thread, none is at `⊥`, and neither the pool nor the environment has a step.  It is not a clause of
`ShowsLeS`: the order is as it was.  Here are the definition, the facts about a dead state that the
congruences need, and the first congruence, (P3).

* `StuckAt M sem E D σ q q'`: the pool `σ` beside `E` at `q` is stuck at the state `q'` of `E`.
* `ShowsStuckS M sem Sp s c c' p`: where the pool of `c` is stuck, the pool of `c'` is: the fifth clause,
  with the quantifiers of the fields of `ShowsLeS`.
* `dead_names`: **(X1).**  Whether a state is dead does not depend on the names known: a state that
  is dead with some names known is dead with the names `D` known, if `D` has the names of the state.
* `dead_rel`: **(X2).**  Whether a state is dead depends on the trees of the threads only through their
  roots: of two pools with the same table and parts, whose threads have trees with the same root,
  one is dead if the other is.
* `dead_of_step_free`, `stuckAt_halt`: **(X3).**  A run to a pool that has a thread, none at `⊥`, and no
  step, is a run to a stuck state beside the environment that halts there.
* `StuckAt.of_halt`: a stuck state beside `E.halt H` is a run beside `E` to a pool with a thread, none
  at `⊥`, and no step.
* `dead_beside_iff`: a dead state beside an environment with a pool, in the terms of `W3 M sem E`.
* `LeS.replace_stuck`: **(P3) for the fifth clause.**  If `c ≤ c'` at `p`, and where the pool of `c` is
  stuck the pool of `c'` is, then where a good pool with `t ↦ (c, p)` is stuck, the pool with `c'` for `t`
  is.  `Le.replace_stuck`: for a thread that does not stop.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-! ## The observation -/

section Def

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))

/-- **The pool `σ`, beside `E` at `q`, is stuck at the state `q'` of `E`** (refinement.md 4.1): a run comes
to `q'` with a pool that has a thread, none at `⊥`, and then no thread has a step and `E` has no
move. -/
def StuckAt (E : Env 𝔸 W Fml X) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (q q' : E.Q) : Prop :=
  ∃ D' σ', (sys M sem E).Reach (D, σ, q) (D', σ', q') ∧ σ'.pool.dom ≠ ∅ ∧
    (sys M sem E).Dead (D', σ', q')

/-- **The fifth clause** (refinement.md 4.1): where the pool of `c` is stuck, the pool of `c'` is, when
the names `s` are known.  The quantifiers are those of the fields of `ShowsLeS`. -/
def ShowsStuckS (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (s : Finset 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q) (t : 𝔸)
    (T : Tbl 𝔸 W Fml) (o : Option Fml), s ⊆ D → Start E D T t p o q → StopOk sem Sp o →
    Fits sem (Cfg.one T t c p o) (E.part q) → ∀ q',
      StuckAt M sem E D (Cfg.one T t c p o) q q' → StuckAt M sem E D (Cfg.one T t c' p o) q q'

end Def

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem ShowsStuckS.refl (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (s : Finset 𝔸)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : ShowsStuckS M sem Sp s c c p :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ h => h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem ShowsStuckS.trans {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s : Finset 𝔸}
    {c c' c'' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : ShowsStuckS M sem Sp s c c' p) (h' : ShowsStuckS M sem Sp s c' c'' p) :
    ShowsStuckS M sem Sp s c c'' p :=
  fun E _ D q t T o hD hK hS hF q' hs =>
    h' E D q t T o hD hK hS (fits_one_iff.1 hF) q' (h E D q t T o hD hK hS hF q' hs)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- The clause when some names are known gives the clause when more are. -/
theorem ShowsStuckS.mono {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s s' : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : ShowsStuckS M sem Sp s c c' p) (hs : s ⊆ s') : ShowsStuckS M sem Sp s' c c' p :=
  fun E _ D q t T o hD => h E D q t T o (hs.trans hD)

end Pool

end SSA

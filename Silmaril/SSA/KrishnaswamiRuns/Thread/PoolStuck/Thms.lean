module

public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuck.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolReplace.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRuns.Thread.PoolStuck

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolStuck.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

section Replace

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D s : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-- **(P3) for the fifth clause, with the invariant** (refinement.md 4.2, 4.11).  Let `c'` show what `c`
shows at `p`, and let the pool of `c'` be stuck where the pool of `c` is.  Let no run beside `E` of the
pool `σ`, with the thread `t` at `c` with the part `p`, come to a fault, and no run of the pool with `c'`
for `t`; `E` is an environment with names, and the names of the state are known and support `c'`.
Then where `σ` is stuck beside `E`, the pool with `c'` for `t` is.

The stuck state of `σ` is a state of `{t ↦ c}` beside `E` with the other threads (`split_sim_via_sound`), and it is dead
there (`merge_sim`, a simulation back).  If `{t ↦ c}` has a thread there, it is stuck, and so is `{t ↦ c'}`.
If it has none, it has ended, and `{t ↦ c'}` has the same end; that state is dead, whatever names are
known (`dead_names`).  The run of `{t ↦ c'}` is a run of the pool with `c'` (`merge_sim`), and its last state is
dead (`split_sim_via_sound`, `dead_names`). -/
theorem ShowsLeS.replace_stuck (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsLeS M sem Sp s c c' p) (hc' : Supports (↑s : Set 𝔸) c')
    (hst : ShowsStuckS M sem Sp s c c' p) (hsD : s ⊆ D)
    (ht : σ.pool.val t = some (c, p)) {q : E.Q} (hK : Known E D σ q)
    (hG : Sound M sem E (D, σ, q)) (hG₂ : Sound M sem E (D, σ.setThr t c' p, q))
    (hSp : StopOk sem Sp (σ.tok.val t)) :
    ∀ q', StuckAt M sem E D σ q q' → StuckAt M sem E D (σ.setThr t c' p) q q' :=
  ShowsLeS.proof_replace_stuck hW hM hE hI hsem h hc' hst hsD ht hK hG hG₂ hSp

/-- **(P3) for the fifth clause**, for a good pool (refinement.md 4.2).  Let `c ≤ c'` at `p`, and let the
pool of `c'` be stuck where the pool of `c` is.  Let the pool `σ`, with the thread `t` at `c` with the part
`p`, be good beside `E`, an environment with names, with the names of the state known.  Then where `σ`
is stuck beside `E`, the pool with `c'` for `t` is. -/
theorem LeSRev.replace_stuck_via_sound (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : LeSRev M sem Sp s c c' p) (hst : ShowsStuckS M sem Sp s c c' p) (hsD : s ⊆ D)
    (ht : σ.pool.val t = some (c, p)) {q : E.Q} (hK : Known E D σ q)
    (hG : GoodRev M sem D σ (E.part q)) (hSp : StopOk sem Sp (σ.tok.val t)) :
    ∀ q', StuckAt M sem E D σ q q' → StuckAt M sem E D (σ.setThr t c' p) q q' :=
  h.shows.replace_stuck hW hM hE hI hsem h.safe'.supports hst hsD ht hK
    (GoodRev.sound (u := (D, σ, q)) hG)
    (GoodRev.sound (u := (D, σ.setThr t c' p, q)) (hG.setThr ht h.safe' hsD hSp)) hSp

end Replace

end Pool

end SSA

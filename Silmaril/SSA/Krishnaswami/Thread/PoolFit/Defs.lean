module

public import Silmaril.SSA.Krishnaswami.Thread.PoolParts.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolFit.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A step keeps the fit (lab-assertions-monad.md 4.6, Lemma 0)

"A step keeps the fit.  An action is local.  A node moves a part between the thread and the table,
and makes or removes a token with its entry."

* `Tbl.Agree.thIns`, `Tbl.Agree.thStop`, `Tbl.Agree.thDel`, `Tbl.Agree.lkIns`, `Tbl.Agree.lkDel`: the
  tokens that agree with a table, after a change of an entry.  `Tbl.Agree.runIns`, `Tbl.Agree.runDel`: with
  a run token more or less, for a thread that the table does not have running.
* `Lbl.adj l z`: the whole `z` with the run token that the node `l` makes, and without the one that it
  takes.
* `Tbl.Good.thIns`, `Tbl.Good.thDel`, `Tbl.Good.lkIns`, `Tbl.Good.lkDel`, `TAct.good`: a node keeps the
  table good.
* `TAct.fitsAt`: a node done with the part at a slot that is not of the table keeps the product
  defined, and the tokens agree with the new table, when the run token of a `fork` is put and that
  of a `stop` is taken.
* `TAct.fitsAt_thr`: so for a thread of the pool, at a node that is not a `fork` or a `stop`.
  `TAct.fitsAt_env`: so for the environment.
* `Cfg.bigJoin_dropTok`: the product without the run token of a thread.
* `Step.fits`: a step of the pool from a pool that fits gives a pool that fits.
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

/-- The whole after a node, with the run token that the node makes, and without the one that it
takes: a `fork` makes the run token of the new thread, and a `stop` takes that of the thread. -/
def Lbl.adj : Lbl 𝔸 W Fml → Part 𝔸 W Fml → Part 𝔸 W Fml
  | .fork a Q, z => (z.1, z.2.1, z.2.2.1, z.2.2.2.insert a ⟨Q⟩)
  | .stop a _, z => (z.1, z.2.1, z.2.2.1, z.2.2.2.erase a)
  | _, z => z

end Pool

end SSA

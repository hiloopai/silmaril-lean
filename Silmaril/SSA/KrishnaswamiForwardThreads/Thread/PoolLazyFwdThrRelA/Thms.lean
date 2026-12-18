module

public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyFwdThrForkA.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyFwdThrBaseA.Thms
import Silmaril.Proofs.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrRelA

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrRelA.lean
   Revision 13afee2b9ea47c395b04dd782f6372515c7e0a50. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V13afee2b.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo FwdMoveThrOk

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- **A held share of a cell made not held**: the whole has the cell `cz` there, which is held; after,
it has it not held. -/
theorem ftr_cell_unheld {ℓ : 𝔸} {c cz : LCell Fml} {e z : Part 𝔸 W Fml}
    (hj : Join e (cell W ℓ c) z) (hc : c.held = true) (hz : z.2.2.1.val ℓ = some cz) :
    Join e (cell W ℓ (c.setHeld false))
      (z.1, z.2.1, z.2.2.1.insert ℓ (cz.setHeld false), z.2.2.2) :=
  proof_ftr_cell_unheld hj hc hz

/-- **The product after a `release` in a table that has the lock held**: the thread `t` gives the part
`r` to the lock `n`, and its share of the cell is not held after.  The product is the one before, with
the cell of `n` not held. -/
theorem ftr_prod_rel {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g za : Part 𝔸 W Fml} {t n : 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p₀ p₁ p' r : Part 𝔸 W Fml} {cl : LCell Fml} {R : Fml}
    (hz : BigJoin (σ.part g) σ.slots za) (ht : σ.pool.val t = some (c, p))
    (hlk : σ.lk.val n = some (R, .held))
    (hj : Join p₀ (cell W n cl) p) (hh : cl.held = true) (hj0 : Join r p₁ p₀)
    (hj1 : Join p₁ (cell W n (cl.setHeld false)) p') (R' : Fml) :
    ∃ cz, za.2.2.1.val n = some cz ∧ cz.held = true ∧
      BigJoin (((σ.withTbl (σ.toTbl.lkIns n (R', .free r))).setThr t c' p').part g)
        ((σ.withTbl (σ.toTbl.lkIns n (R', .free r))).setThr t c' p').slots
        (za.1, za.2.1, za.2.2.1.insert n (cz.setHeld false), za.2.2.2) :=
  proof_ftr_prod_rel hz ht hlk hj hh hj0 hj1 R'

/-- **The part shown is the same after a `release` in the own table** at `n`: the own table has the
entry `e'`, free, at `n` after, the product has its cell at `n` not held, and before the entry was one
that the rest made, or the own table had none at `n` or had it held. -/
theorem ftr_shown_eq {Q₀ : Type u} {x x' : LzSt 𝔸 S W Fml Y Q₀} {n : 𝔸}
    {e' : Fml × LockE (Part 𝔸 W Fml)} {cz : LCell Fml}
    (hlk : x'.pool.lk = x.pool.lk.insert n e') (hfree : e'.2.isHeld = false)
    (hpriv : x'.priv = x.priv)
    (hz : x.prod.2.2.1.val n = some cz) (hczh : cz.held = true)
    (hprod : x'.prod = (x.prod.1, x.prod.2.1, x.prod.2.2.1.insert n (cz.setHeld false), x.prod.2.2.2))
    (hold : n ∈ x.priv ∨ ∀ e, x.pool.lk.val n = some e → e.2.isHeld = true) :
    (LzSt.shown x') = (LzSt.shown x) :=
  proof_ftr_shown_eq hlk hfree hpriv hz hczh hprod hold

end

end SSA.V13afee2b.SC.Pool

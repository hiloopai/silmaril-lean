module

public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyFwdThrForkA.Thms
import Silmaril.Proofs.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrNewA

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrNewA.lean
   Revision 13afee2b9ea47c395b04dd782f6372515c7e0a50. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V13afee2b.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo FwdMoveThrOk
open _root_.SSA.SC.Pool (stripTok)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- **The product after a `newlock` in the table of the pool**: the lock `ℓ` keeps `r`, the thread
has the whole cell for it; the product gets the whole cell of `ℓ`. -/
theorem ftn_newlock_prod {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t ℓ : 𝔸}
    {e c : Tree (thrSigF 𝔸 Fml S).R X} {p p₀ p' r : Part 𝔸 W Fml} {R : Fml}
    (hz : BigJoin (σ.part g) σ.slots z) (ht : σ.pool.val t = some (e, p))
    (hlk : σ.lk.val ℓ = none) (hj1 : Join r p₀ p)
    (hj2 : Join p₀ (cell W ℓ (LCell.full false R)) p') (hzc : ℓ ∉ z.2.2.1.dom) :
    BigJoin (((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t c p').part g)
      ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t c p').slots
      ((z.1, z.2.1, z.2.2.1.insert ℓ (LCell.full false R), z.2.2.2) : Part 𝔸 W Fml) :=
  proof_ftn_newlock_prod hz ht hlk hj1 hj2 hzc

/-- **The tokens of the product after a `newlock`**, without those of `P` and of the new lock: those
of the product before without those of `P`. -/
theorem ftn_strip_newlock {z : Part 𝔸 W Fml} {P : Finset 𝔸} {ℓ : 𝔸} {c : LCell Fml}
    (hℓ : ℓ ∉ tkn z) :
    stripTok (P ∪ {ℓ}) ((z.1, z.2.1, z.2.2.1.insert ℓ c, z.2.2.2) : Part 𝔸 W Fml) =
      stripTok P z :=
  proof_ftn_strip_newlock hℓ

/-- **The part shown is the same** after a step that adds the lock `ℓ` to the own table and to
`priv`, and keeps the product without the tokens of `priv`. -/
theorem ftn_shown_eq {Q₀ : Type u} {x x' : LzSt 𝔸 S W Fml Y Q₀} {ℓ : 𝔸}
    {e : Fml × LockE (Part 𝔸 W Fml)}
    (hlk : x'.pool.lk = x.pool.lk.insert ℓ e) (hpriv : x'.priv = x.priv ∪ {ℓ})
    (hℓ : ℓ ∉ x.pool.lk.dom)
    (hst : stripTok x'.priv x'.prod = stripTok x.priv x.prod) : (LzSt.shown x') = (LzSt.shown x) :=
  proof_ftn_shown_eq hlk hpriv hℓ hst

end

end SSA.V13afee2b.SC.Pool

module

public import Silmaril.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrDesA.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrDesA

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrDesA.lean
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

/-- **The product after a `destroy` in the table of a pool**: the thread `t` with the whole cell of
`ℓ` (not held) in its part destroys the lock, which is free with `r`; the product loses the cell. -/
theorem fty_destroy_prod {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z p p₀ p' r : Part 𝔸 W Fml}
    {t ℓ : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} (c' : Tree (thrSigF 𝔸 Fml S).R X) {R : Fml}
    (hz : BigJoin (σ.part g) σ.slots z) (ht : σ.pool.val t = some (c, p))
    (hl : σ.lk.val ℓ = some (R, .free r)) (hj : Join p₀ (cell W ℓ (LCell.full false R)) p)
    (hj' : Join p₀ r p') :
    BigJoin (((σ.withTbl (σ.toTbl.lkDel ℓ)).setThr t c' p').part g)
      ((σ.withTbl (σ.toTbl.lkDel ℓ)).setThr t c' p').slots
      ((z.1, z.2.1, z.2.2.1.erase ℓ, z.2.2.2) : Part 𝔸 W Fml) ∧
    Join ((z.1, z.2.1, z.2.2.1.erase ℓ, z.2.2.2) : Part 𝔸 W Fml) (cell W ℓ (LCell.full false R))
      z :=
  proof_fty_destroy_prod c' hz ht hl hj hj'

/-- **A `destroy` of a lock that the rest made.** -/
theorem fty_priv (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtyCaseOk M sem E fz own G Rs F τz d Jr (fun θ _ x ℓ _ => θ ℓ ∈ x.priv) :=
  proof_fty_priv E fz own G Rs F τz d Jr

/-- **A `destroy` of a private copy that the rest holds free**: the cell is parked. -/
theorem fty_copy (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtyCaseOk M sem E fz own G Rs F τz d Jr
      (fun θ _ x ℓ _ => θ ℓ ∉ x.priv ∧ ∃ e, x.pool.lk.val (θ ℓ) = some e ∧ e.2.isHeld = false) :=
  proof_fty_copy E fz own G Rs F τz d Jr

end

end SSA.V13afee2b.SC.Pool

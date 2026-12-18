module

public import Silmaril.SSA.StageOccupied.Defs
public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyS4Inv.Defs
import Silmaril.Proofs.SSA.StageOccupied.Exclusion

/-! Independent extension of Neel Krishnaswami's *ssa-v2* §4.15, clause (I4).
    A raw chain consults the tokens and the table. To replay it with
    a different heap, that heap must join with the heaps in the table. -/

public section
universe u
namespace SSA.Pool.StageOccupied
open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Vcf4d4394.SC.Pool (RawChain slotOwn)
open SSA.V79f482db.SC.Pool (IsTake)
open SSA.V96c4f21a.SC.Pool (NoExp)
open SSA.Ve2a996fe.SC.Pool (LzSt)
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml X : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {σ σ₁ : Cfg 𝔸 S W Fml X} {g g₁ : Part 𝔸 W Fml}

/-- Transport Krishnaswami's actual (I4) with no fit premise at the
target. The liberal heap at the source is a subheap of the shown part. -/
theorem noExp_heap {Q Y : Type u} {x y : LzSt 𝔸 S W Fml Y Q}
    {gs e e' : Part 𝔸 W Fml} {f : W}
    (old : NoExp sem σ e x) (fit : Fits sem σ gs) (fr : Join e.1 f gs.1)
    (tok : e'.2 = e.2) (locks : y.pool.lk = x.pool.lk) (priv : y.priv = x.priv) :
    NoExp sem σ e' y :=
  Proofs.noExp_heap old fit fr tok locks priv

end SSA.Pool.StageOccupied

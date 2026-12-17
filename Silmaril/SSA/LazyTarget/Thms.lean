module

public import Silmaril.SSA.LazyTarget.Defs
import Silmaril.Proofs.SSA.LazyTarget.Construction

/- Independent Silmaril proof (2026-12-17) for the initial target of (S6) in
   Neel Krishnaswami's ssa-v2, notes/concurrent/refinement.md §4.15.
   SC/Thread/PoolLazyBack at 4648594c6300d96144a76f874f32d20dd76526cc.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V4648594c.SC.Pool.Entry

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (stripTok stripTok_empty markHeld_empty LibSt)
open scoped Pointwise ProdAlg

universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W Fml X Y Z : Type u}

variable [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {σ : Cfg 𝔸 S W Fml Z} {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-- With an empty ghost, construct the initial target of the backward
relation for any predicted list. The source table and the fitting whole
are unchanged. The old liberal observer takes the source peers. -/
theorem target (fz : Z → Y) (D : Finset 𝔸) {bs : List (𝔸 × 𝔸)} {z : Part 𝔸 W Fml}
    (hx : AtEntry x) (hσ : σ.out = FMap.empty) (hf : FitsAt sem σ x.shown z)
    (hold : BigJoin (x.env.pool.part (E.part x.env.env)) x.env.pool.slots x.env.prod)
    (hd : Disjoint x.env.pool.pool.dom σ.pool.dom)
    (ha : ∀ s c r, σ.pool.val s = some (c, r) → Disjoint (tkn r) x.env.priv)
    (hj : Disjoint σ.tok.dom x.env.priv) (hr : Disjoint (tkn σ.rest) x.env.priv)
    (hm : PrAt bs x) :
    let U := (bs.map Prod.snd).toFinset
    let τ := (bdPerm bs • x.pool).withTbl σ.toTbl
    ∃ y, LzBackT M sem E fz bs ⟨∅⟩ D σ x.shown x (D ∪ U) τ y ∧
      FitsAt sem τ (stripTok y.priv y.prod) z ∧ y.free = x.env.free ∪ (U \ D) :=
  Proofs.target fz D hx hσ hf hold hd ha hj hr hm

end SSA.V4648594c.SC.Pool.Entry

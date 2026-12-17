module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazy.Thms
import Silmaril.Proofs.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackAux

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackAux.lean
   Revision e2a996fe3f3f08d3454da360d261b7ca5561746a. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Ve2a996fe.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- The cell shown at a name: that of the product, as held if the name is a private copy of a lock
that is free in the own table. -/
theorem LzSt.shown_cell_val {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) (n : 𝔸) :
    (LzSt.shown x).2.2.1.val n =
      if n ∈ x.priv then none
      else if (x.pool.lk.val n).map (fun e => e.2.isHeld) = some false then
        (x.prod.2.2.1.val n).map fun c => c.setHeld true
      else x.prod.2.2.1.val n :=
  LzSt.proof_shown_cell_val x n

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- The cell shown at a private copy of a lock that is free in the own table: the cell of the
product, as held. -/
theorem LzSt.shown_cell {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) {n : 𝔸}
    {e : Fml × LockE (Part 𝔸 W Fml)} (h1 : x.pool.lk.val n = some e) (hf : e.2.isHeld = false)
    (h2 : n ∉ x.priv) :
    (LzSt.shown x).2.2.1.val n = (x.prod.2.2.1.val n).map fun c => c.setHeld true :=
  LzSt.proof_shown_cell x h1 hf h2

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- The cell shown at a name that is no private copy of a lock that is free in the own table, and that
the rest did not make: that of the product. -/
theorem LzSt.shown_cell_nf {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) {n : 𝔸}
    (h1 : ∀ e, x.pool.lk.val n = some e → e.2.isHeld = true) (h2 : n ∉ x.priv) :
    (LzSt.shown x).2.2.1.val n = x.prod.2.2.1.val n :=
  LzSt.proof_shown_cell_nf x h1 h2

end

end SSA.Ve2a996fe.SC.Pool

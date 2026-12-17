module

public import Silmaril.SSA.KrishnaswamiForwardS4.Thread.PoolLazyFwd.Shared.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwd.lean
   Revision 79f482db6a92dbb0509b36a24a5344ffa65aabf9. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V79f482db.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.V710257e1.SC.Pool
open _root_.SSA.Vc314fd3e.SC.Pool hiding FwdAt CopyKept FwdStartOk FwdStepOk FwdMoveOk
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- **What is to be shown of a move of the real environment that goes on** (a step of a thread of the
rest, the move in which the rest goes on from the result of the round, a step of an old thread, a move
of `E`): the lazy environment has a move with the same mark, and after it moves that are not marked
(the second half of a binding, and the private copies that can be put), to a state of the rest layer
in the relation with the state after.  A move that is no step of a thread of the rest leaves the real
table as it is at the private copies that are read ((S4)); what a thread of the rest is given by a
take that the own table does not answer (`TakesOut`: the result that it goes on from, the part of an
entry of the table of the pool) names no stand-in of the liberal environment that is not made, the
label being read at the type `Z` of the lazy side (of a result that goes on only what `τz` shows is
given: the half that it drops may name such a stand-in, and the lazy rest then names it too); both
are given by (S4) (`FwdRunOk`, `PoolLazyS4.lean`); the renaming after agrees with the one before on
the names known; the
results of the real pool are good; the real rest
has no result after the move (the thread of the loop stays in the pool); and once the result of the
round is taken the real pool has no result after the move.  A proposition: it is not proved. -/
def FwdMoveOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E fz own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    FwdAt M sem E own G Rs F τz d θ pre gh x r l →
    (sys M sem (Env.goOn M sem E F d)).move r acc r' →
    ((∀ (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr),
        ¬ RsThr M sem (SSA.SC.Pool.Env.liberal M sem E F) d r.2.2 B N lb r'.2.2) →
      CopyKept θ pre x r.2.1 r'.2.1) →
    (∀ (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (lz : MvLbl 𝔸 W Fml Z),
        RsThr M sem (SSA.SC.Pool.Env.liberal M sem E F) d r.2.2 B N lb r'.2.2 → TakesOut pre x (θ • lb) →
        LRel (fun (z : Zr) (z' : Z) => z' = τz z) (θ • lb) lz →
      Disjoint lz.given x.env.free) →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), r.2.1.out.val s = some (z, p) → Jr z p) →
    r'.2.2.1.out = FMap.empty →
    ((∀ (g : Part 𝔸 W Fml) (sn : Finset 𝔸), x ≠ LzSt.start S Y g x.env sn) →
      r'.2.1.out = FMap.empty) →
    ∃ (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
      (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      (s l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q),
      (sys M sem (Env.lazyOf M sem E G Rs F)).move l acc s ∧
      Relation.ReflTransGen
        (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b) s l' ∧
      (∀ a ∈ r.1, θ' a = θ a) ∧
      FwdAt M sem E own G Rs F τz d θ' pre' gh' x' r' l'

end

end SSA.V79f482db.SC.Pool

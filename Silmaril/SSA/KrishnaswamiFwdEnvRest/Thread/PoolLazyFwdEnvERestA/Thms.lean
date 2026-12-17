module

public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdEnv.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdTok.Thms
import Silmaril.Proofs.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdEnvERestA

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdEnvERestA.lean
   Revision f0941925ff744392f35ff862be1fee22e9cd6ad8. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vf0941925.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

omit [Infinite 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] in
/-- The tokens of a part without the names of `P` are tokens of the part, and none is in `P`. -/
theorem fee_tkn_strip (P : Finset 𝔸) (x : Part 𝔸 W Fml) :
    tkn (stripTok P x) ⊆ tkn x ∧ Disjoint (tkn (stripTok P x)) P :=
  proof_fee_tkn_strip P x

/-- **A move of a tight `E` beside a pool knows only the names that it makes.** -/
theorem fee_bsEnv_tight {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    (hT : ∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
      E.move q B N l acc q' → N = B)
    {x x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Y}
    {acc : Bool} (h : BsEnv sem E x B N l acc x') : N = B :=
  proof_fee_bsEnv_tight hT h

/-- **A move of the environment of the real pool of the round is a move of the lazy pool of the
round** with the same table, at a label that is no `cont`, read at the type of the lazy side.  The
pools after are again the pool of the round at the two types, with the same table. -/
theorem fee_move_round {τz : Zr → Z} {σa σa' : Cfg 𝔸 S W Fml Zr} {σb : Cfg 𝔸 S W Fml Z}
    {g g' : Part 𝔸 W Fml} {la : MvLbl 𝔸 W Fml Zr} {l₀ : MvLbl 𝔸 W Fml Y}
    (hR : RoundPool τz σa σb) (ht : σa.toTbl = σb.toTbl) (hla : LRel NoRes la l₀)
    (h : Move sem σa g la σa' g') :
    ∃ (lz : MvLbl 𝔸 W Fml Z) (σb' : Cfg 𝔸 S W Fml Z), LRel NoRes lz l₀ ∧
      Move sem σb g lz σb' g' ∧ RoundPool τz σa' σb' ∧ σa'.toTbl = σb'.toTbl :=
  proof_fee_move_round hR ht hla h

/-- **A move of `E` beside the old threads, at a start state of the lazy environment**, at any
label: the lazy environment moves to the start state over the state after, which has seen the names
made and those of the label. -/
theorem fee_lazy_move_start {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Dl sn B : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Z} {e e' : LibSt 𝔸 S W Fml Y E.Q} {acc : Bool}
    {zl : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y}
    (hl : LRel NoRes l l₀)
    (hbs : BsEnv sem E (e.pool, e.prod, e.env) B B l₀ acc (e'.pool, e'.prod, e'.env))
    (hfr : e'.free = e.free) (hpv : e'.priv = e.priv)
    (hok : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E F).part e) l₀ ((SSA.SC.Pool.Env.liberal M sem E F).part e'))
    (hfit : FitsAt sem σ ((SSA.SC.Pool.Env.liberal M sem E F).part e) zl)
    (hmv : Move sem σ ((SSA.SC.Pool.Env.liberal M sem E F).part e) l σ' ((SSA.SC.Pool.Env.liberal M sem E F).part e'))
    (hfit' : Fits sem σ' ((SSA.SC.Pool.Env.liberal M sem E F).part e'))
    (hd : Disjoint B (Dl ∪ supp (𝔸 := 𝔸) zl.1)) :
    (sys M sem (Env.lazyOf M sem E G Rs F)).move
      (Dl, σ, Sum.inl (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e) e sn)) acc
      (Dl ∪ B ∪ supp (𝔸 := 𝔸) zl.1, σ',
        Sum.inl (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e') e' (sn ∪ B ∪ l.names))) :=
  proof_fee_lazy_move_start hl hbs hfr hpv hok hfit hmv hfit' hd

end SSA.Vf0941925.SC.Pool

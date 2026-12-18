module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdThrBaseA.Thms
public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwdThr.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdTok.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdStepNew.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyBackInvThr.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdKey.Thms
public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwdPriv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrBaseA

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrBaseA.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}

/-- **When the real rest has a thread**, the real pool of the round has no result and the invariants of
the lazy side hold, at the state with no stand-in that is not made. -/
theorem FwdAtW.ftb_inv {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) (hρ : r.2.2.1.pool ≠ FMap.empty) :
    r.2.1.out = FMap.empty ∧
      BackInv (Q := E.Q) sem own G gh l.1 l.2.1 (LzSt.noFree x)
        ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) (E.part x.env.env) :=
  FwdAtW.proof_ftb_inv hat hρ

/-- **The lazy move and the relation without `dirty` after a step answered by `LzThr.out`**, at the
state `x.ftbOut xp xg Bl lbl` (the common part of `fwdThr_out_skelW` and `fwdThr_out_skel`).  The real move is a
move of the environment that goes on that keeps the state `o` of the liberal environment (a step of a
thread of the rest).  The lazy answer is one move `LzThr.out` of the rest layer from `x` to
`x.ftbOut xp xg Bl lbl`, beside the move `hMl` of the lazy pool, and nothing after it.  The clauses of
`FwdAt` after that depend on the kind are hypotheses; the others are proved here.  The new renaming
`θ'` agrees with `θ` on the names known before. -/
theorem fwdThr_out_atW {fz : Z → Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E fz own G Rs F τz d Jr)
    {θ θ' : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {ρ ρ' : Cfg 𝔸 S W Fml Y} {g g' : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {N : Finset 𝔸} {z : Part 𝔸 W Fml} {acc : Bool}
    {Dl : Finset 𝔸} {σl σl' : Cfg 𝔸 S W Fml Z} {zl : Part 𝔸 W Fml}
    {sl : 𝔸} {Bl Nl : Finset 𝔸} {lbl : MvLbl 𝔸 W Fml Z} {l₀l : MvLbl 𝔸 W Fml Y}
    {xp : Cfg 𝔸 S W Fml Y} {xg : Part 𝔸 W Fml}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, g, o)) (Dl, σl, Sum.inl x))
    (hag : ∀ a ∈ D, θ' a = θ a) (hρ : ρ.pool ≠ FMap.empty)
    -- the real move
    (hmvR : (sys M sem (Env.goOn M sem E F d)).move (D, σr, (ρ, g, o)) acc
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', (ρ', g', o)))
    (hacc : acc = true → F o.env)
    -- the lazy move
    (hFl : FitsAt sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) zl)
    (hll : LRel NoRes lbl l₀l) (hbsl : BStep M sem x.pool sl Bl Nl l₀l xp)
    (hmade : l₀l.made = ∅)
    (hrel : ∀ (ℓ : 𝔸) (r : Part 𝔸 W Fml), l₀l = .node (.release ℓ r) → x.pool.lk.val ℓ = none)
    (hstp : ∀ (a : 𝔸) (p : Part 𝔸 W Fml), l₀l = .node (.stop a p) → stripTok x.priv p = p)
    (hprod : BigJoin (xp.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) xp.slots xg)
    (hhid : Disjoint lbl.names x.env.free) (hw : Disjoint lbl.names x.wait)
    (hNs : Nl ⊆ x.seen ∪ Bl ∪ lbl.names)
    (hMl : Move sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) lbl σl' (SSA.Ve2a996fe.SC.Pool.LzSt.shown (SSA.Vf0941925.SC.Pool.LzSt.ftbOut x xp xg Bl lbl)))
    (hFl' : Fits sem σl' (SSA.Ve2a996fe.SC.Pool.LzSt.shown (SSA.Vf0941925.SC.Pool.LzSt.ftbOut x xp xg Bl lbl)))
    (hBl : Disjoint Bl (Dl ∪ supp (𝔸 := 𝔸) zl.1))
    -- the clauses after that depend on the kind
    (hnames : ∃ s : Finset 𝔸, s ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧ Supports (↑s : Set 𝔸) σr' ∧
      Supports (↑s : Set 𝔸) ((ρ', g', o) : (Env.goOn M sem E F d).Q) ∧
      ∀ a ∈ s, θ' a ∈ Dl ∪ Nl ∪ supp (𝔸 := 𝔸) zl.1)
    (hround : RoundPool τz (θ' • σr') σl')
    (hpre : ∀ b ∈ pre, b.2 ∉ Bl ∪ lbl.names)
    (hrest : BackPool (bdPerm pre) σl' (SSA.Vf0941925.SC.Pool.LzSt.ftbOut x xp xg Bl lbl) (θ' • ρ'))
    (htbl : BackTbl (bdPerm pre) ∅ σl' (SSA.Vf0941925.SC.Pool.LzSt.ftbOut x xp xg Bl lbl)
      ((θ' • ρ').withTbl (θ' • σr').toTbl))
    (hrestTbl : ρ'.toTbl = Tbl.nil) (hrestOut : ρ'.out = FMap.empty)
    (hprodR : BigJoin (ρ'.part ((SSA.SC.Pool.Env.liberal M sem E F).part o)) ρ'.slots g')
    (htk : Disjoint (tkn xg) x.env.free)
    (hρ' : ρ'.pool ≠ FMap.empty) (hout : σr'.out = FMap.empty)
    (hFr : Fits sem σr' g') :
    (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σl, Sum.inl x) acc
        (Dl ∪ Nl ∪ supp (𝔸 := 𝔸) zl.1, σl', Sum.inl (SSA.Vf0941925.SC.Pool.LzSt.ftbOut (Q := LibSt 𝔸 S W Fml Y E.Q) x xp xg Bl lbl)) ∧
      FwdAtW M sem E own G Rs F τz d θ' pre gh (SSA.Vf0941925.SC.Pool.LzSt.ftbOut (Q := LibSt 𝔸 S W Fml Y E.Q) x xp xg Bl lbl)
        (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', (ρ', g', o))
        (Dl ∪ Nl ∪ supp (𝔸 := 𝔸) zl.1, σl', Sum.inl (SSA.Vf0941925.SC.Pool.LzSt.ftbOut (Q := LibSt 𝔸 S W Fml Y E.Q) x xp xg Bl lbl)) :=
  proof_fwdThr_out_atW H hat hag hρ hmvR hacc hFl hll hbsl hmade hrel hstp hprod hhid hw hNs hMl hFl' hBl hnames hround hpre hrest htbl hrestTbl hrestOut hprodR htk hρ' hout hFr

/-- **The skeleton of a step of a thread of the rest answered by `LzThr.out`, without `dirty`.**  The real move is a
move of the environment that goes on that keeps the state `o` of the liberal environment (a step of a
thread of the rest).  The lazy answer is one move `LzThr.out` of the rest layer from `x` to
`x.ftbOut xp xg Bl lbl`, beside the move `hMl` of the lazy pool, and nothing after it.  The clauses of
`FwdAt` after that depend on the kind are hypotheses; the others are proved here.  The new renaming
`θ'` agrees with `θ` on the names known before. -/
theorem fwdThr_out_skelW {fz : Z → Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E fz own G Rs F τz d Jr)
    {θ θ' : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {ρ ρ' : Cfg 𝔸 S W Fml Y} {g g' : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {N : Finset 𝔸} {z : Part 𝔸 W Fml} {acc : Bool}
    {Dl : Finset 𝔸} {σl σl' : Cfg 𝔸 S W Fml Z} {zl : Part 𝔸 W Fml}
    {sl : 𝔸} {Bl Nl : Finset 𝔸} {lbl : MvLbl 𝔸 W Fml Z} {l₀l : MvLbl 𝔸 W Fml Y}
    {xp : Cfg 𝔸 S W Fml Y} {xg : Part 𝔸 W Fml}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, g, o)) (Dl, σl, Sum.inl x))
    (hag : ∀ a ∈ D, θ' a = θ a) (hρ : ρ.pool ≠ FMap.empty)
    -- the real move
    (hmvR : (sys M sem (Env.goOn M sem E F d)).move (D, σr, (ρ, g, o)) acc
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', (ρ', g', o)))
    (hacc : acc = true → F o.env)
    -- the lazy move
    (hFl : FitsAt sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) zl)
    (hll : LRel NoRes lbl l₀l) (hbsl : BStep M sem x.pool sl Bl Nl l₀l xp)
    (hmade : l₀l.made = ∅)
    (hrel : ∀ (ℓ : 𝔸) (r : Part 𝔸 W Fml), l₀l = .node (.release ℓ r) → x.pool.lk.val ℓ = none)
    (hstp : ∀ (a : 𝔸) (p : Part 𝔸 W Fml), l₀l = .node (.stop a p) → stripTok x.priv p = p)
    (hprod : BigJoin (xp.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) xp.slots xg)
    (hhid : Disjoint lbl.names x.env.free) (hw : Disjoint lbl.names x.wait)
    (hNs : Nl ⊆ x.seen ∪ Bl ∪ lbl.names)
    (hMl : Move sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) lbl σl' (SSA.Ve2a996fe.SC.Pool.LzSt.shown (SSA.Vf0941925.SC.Pool.LzSt.ftbOut x xp xg Bl lbl)))
    (hFl' : Fits sem σl' (SSA.Ve2a996fe.SC.Pool.LzSt.shown (SSA.Vf0941925.SC.Pool.LzSt.ftbOut x xp xg Bl lbl)))
    (hBl : Disjoint Bl (Dl ∪ supp (𝔸 := 𝔸) zl.1))
    -- the clauses after that depend on the kind
    (hnames : ∃ s : Finset 𝔸, s ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧ Supports (↑s : Set 𝔸) σr' ∧
      Supports (↑s : Set 𝔸) ((ρ', g', o) : (Env.goOn M sem E F d).Q) ∧
      ∀ a ∈ s, θ' a ∈ Dl ∪ Nl ∪ supp (𝔸 := 𝔸) zl.1)
    (hround : RoundPool τz (θ' • σr') σl')
    (hpre : ∀ b ∈ pre, b.2 ∉ Bl ∪ lbl.names)
    (hrest : BackPool (bdPerm pre) σl' (SSA.Vf0941925.SC.Pool.LzSt.ftbOut x xp xg Bl lbl) (θ' • ρ'))
    (htbl : BackTbl (bdPerm pre) ∅ σl' (SSA.Vf0941925.SC.Pool.LzSt.ftbOut x xp xg Bl lbl)
      ((θ' • ρ').withTbl (θ' • σr').toTbl))
    (hrestTbl : ρ'.toTbl = Tbl.nil) (hrestOut : ρ'.out = FMap.empty)
    (hprodR : BigJoin (ρ'.part ((SSA.SC.Pool.Env.liberal M sem E F).part o)) ρ'.slots g')
    (htk : Disjoint (tkn xg) x.env.free)
    (hρ' : ρ'.pool ≠ FMap.empty) (hout : σr'.out = FMap.empty)
    (hFr : Fits sem σr' g') :
    FwdMoveToW M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', (ρ', g', o))
      (Dl, σl, Sum.inl x) :=
  proof_fwdThr_out_skelW H hat hag hρ hmvR hacc hFl hll hbsl hmade hrel hstp hprod hhid hw hNs hMl hFl' hBl hnames hround hpre hrest htbl hrestTbl hrestOut hprodR htk hρ' hout hFr

/-- **The skeleton of a step of a thread of the rest answered by `LzThr.out`.**  The real move is a
move of the environment that goes on that keeps the state `o` of the liberal environment (a step of a
thread of the rest).  The lazy answer is one move `LzThr.out` of the rest layer from `x` to
`x.ftbOut xp xg Bl lbl`, beside the move `hMl` of the lazy pool, and nothing after it.  The clauses of
`FwdAt` after that depend on the kind are hypotheses; the others are proved here.  The new renaming
`θ'` agrees with `θ` on the names known before. -/
theorem fwdThr_out_skel {fz : Z → Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E fz own G Rs F τz d Jr)
    {θ θ' : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {ρ ρ' : Cfg 𝔸 S W Fml Y} {g g' : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {N : Finset 𝔸} {z : Part 𝔸 W Fml} {acc : Bool}
    {Dl : Finset 𝔸} {σl σl' : Cfg 𝔸 S W Fml Z} {zl : Part 𝔸 W Fml}
    {sl : 𝔸} {Bl Nl : Finset 𝔸} {lbl : MvLbl 𝔸 W Fml Z} {l₀l : MvLbl 𝔸 W Fml Y}
    {xp : Cfg 𝔸 S W Fml Y} {xg : Part 𝔸 W Fml}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, g, o)) (Dl, σl, Sum.inl x))
    (hag : ∀ a ∈ D, θ' a = θ a) (hρ : ρ.pool ≠ FMap.empty)
    -- the real move
    (hmvR : (sys M sem (Env.goOn M sem E F d)).move (D, σr, (ρ, g, o)) acc
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', (ρ', g', o)))
    (hacc : acc = true → F o.env)
    -- the lazy move
    (hFl : FitsAt sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) zl)
    (hll : LRel NoRes lbl l₀l) (hbsl : BStep M sem x.pool sl Bl Nl l₀l xp)
    (hmade : l₀l.made = ∅)
    (hrel : ∀ (ℓ : 𝔸) (r : Part 𝔸 W Fml), l₀l = .node (.release ℓ r) → x.pool.lk.val ℓ = none)
    (hstp : ∀ (a : 𝔸) (p : Part 𝔸 W Fml), l₀l = .node (.stop a p) → stripTok x.priv p = p)
    (hprod : BigJoin (xp.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) xp.slots xg)
    (hhid : Disjoint lbl.names x.env.free) (hw : Disjoint lbl.names x.wait)
    (hNs : Nl ⊆ x.seen ∪ Bl ∪ lbl.names)
    (hMl : Move sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) lbl σl' (SSA.Ve2a996fe.SC.Pool.LzSt.shown (SSA.Vf0941925.SC.Pool.LzSt.ftbOut x xp xg Bl lbl)))
    (hFl' : Fits sem σl' (SSA.Ve2a996fe.SC.Pool.LzSt.shown (SSA.Vf0941925.SC.Pool.LzSt.ftbOut x xp xg Bl lbl)))
    (hBl : Disjoint Bl (Dl ∪ supp (𝔸 := 𝔸) zl.1))
    -- the clauses after that depend on the kind
    (hnames : ∃ s : Finset 𝔸, s ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧ Supports (↑s : Set 𝔸) σr' ∧
      Supports (↑s : Set 𝔸) ((ρ', g', o) : (Env.goOn M sem E F d).Q) ∧
      ∀ a ∈ s, θ' a ∈ Dl ∪ Nl ∪ supp (𝔸 := 𝔸) zl.1)
    (hround : RoundPool τz (θ' • σr') σl')
    (hpre : ∀ b ∈ pre, b.2 ∉ Bl ∪ lbl.names)
    (hrest : BackPool (bdPerm pre) σl' (SSA.Vf0941925.SC.Pool.LzSt.ftbOut x xp xg Bl lbl) (θ' • ρ'))
    (htbl : BackTbl (bdPerm pre) ∅ σl' (SSA.Vf0941925.SC.Pool.LzSt.ftbOut x xp xg Bl lbl)
      ((θ' • ρ').withTbl (θ' • σr').toTbl))
    (hrestTbl : ρ'.toTbl = Tbl.nil) (hrestOut : ρ'.out = FMap.empty)
    (hdirty : ∀ (ℓ : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), xp.lk.val ℓ = some (R, .free p) →
      ℓ ∉ x.priv →
      ¬ Disjoint (MvLbl.node (.release ℓ p) : MvLbl 𝔸 W Fml Z).names (x.wait ∪ x.env.free) ∨
      (∃ (ℓ' : 𝔸) (R' : Fml) (p' : Part 𝔸 W Fml), ℓ' ∈ p.2.2.1.dom ∧ ℓ' ∉ x.priv ∧
        xp.lk.val ℓ' = some (R', .free p')) ∨
      ¬ Disjoint (tkn p) (tkn x.park))
    (hprodR : BigJoin (ρ'.part ((SSA.SC.Pool.Env.liberal M sem E F).part o)) ρ'.slots g')
    (htk : Disjoint (tkn xg) x.env.free)
    (hρ' : ρ'.pool ≠ FMap.empty) (hout : σr'.out = FMap.empty)
    (hFr : Fits sem σr' g') :
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', (ρ', g', o))
      (Dl, σl, Sum.inl x) :=
  proof_fwdThr_out_skel H hat hag hρ hmvR hacc hFl hll hbsl hmade hrel hstp hprod hhid hw hNs hMl hFl' hBl hnames hround hpre hrest htbl hrestTbl hrestOut hdirty hprodR htk hρ' hout hFr

end

end SSA.Vf590ad4c.SC.Pool

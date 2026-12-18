module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdThrForkA.Thms
public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwdThr.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdTok.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdStepNew.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdStepSkel.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyBackInvThr.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdKey.Thms
public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwdPriv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrForkA

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrForkA.lean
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

/-- **The skeleton of a step `LzThr.own`, without `dirty`**: the lazy move by `LzThr.own` (the data of
the constructor, at the state `x`) exists, and `FwdAtW` holds after it at the renaming `θ`, given the real
move, the clauses that depend on the kind of the step (`s'` and what follows it), and the phase after
the result of the round is taken (`hpool`).  The clause `phase` comes from `backInv_thr_own`, `fitL`
from a part shown that does not change (`hsh`), `env`, `libFree` and `gFree` from an environment that
does not change (`henv`). -/
theorem ftf_fwdAtW_own {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E fz own G Rs F τz d Jr)
    {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q}
    {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {z : Part 𝔸 W Fml} {acc : Bool}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z} {zl : Part 𝔸 W Fml}
    {σ₂' : Cfg 𝔸 S W Fml Y} {T₁ : Tbl 𝔸 W Fml} {k₀ k' r' g₁' : Part 𝔸 W Fml} {s₁ : 𝔸}
    {B' N' : Finset 𝔸}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
    (hfit : FitsAt sem σr q.2.1 z)
    (hrm : (Env.goOn M sem E F d).move q B N lb acc q')
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hF : Fits sem σr' q'.2.1)
    (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hFl : FitsAt sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) zl)
    (hkind : OwnKind x.pool x.priv s₁ T₁ k₀)
    (hst : Step M sem (x.pool.withTbl T₁) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) s₁ B' N' σ₂')
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      x.pool.pool.val s₁ ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hj : Join σ₂'.rest k₀ r') (hjk : Join x.park k₀ k')
    (hprod : BigJoin ((σ₂'.setRest r').part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env))
      (σ₂'.setRest r').slots g₁')
    (hsup : ∀ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x.pool →
      Supports (↑s₀ : Set 𝔸) T₁ ∧ supp k₀ ⊆ s₀)
    (hx' : x' = ⟨σ₂'.setRest r', g₁', x.env, x.wait, x.priv ∪ B', x.bound, x.seen ∪ B', k'⟩)
    (hsh : (SSA.Ve2a996fe.SC.Pool.LzSt.shown x') = (SSA.Ve2a996fe.SC.Pool.LzSt.shown x))
    (hacc : acc = true → F x.env.env) (hN' : N' ⊆ x.seen ∪ B')
    (hd : Disjoint B' (Dl ∪ supp (𝔸 := 𝔸) zl.1))
    (hpool : q.1.pool ≠ FMap.empty) (hpool' : q'.1.pool ≠ FMap.empty)
    (hout' : σr'.out = FMap.empty) (hrestOut : q'.1.out = FMap.empty)
    (henv : q'.2.2 = q.2.2)
    (s' : Finset 𝔸) (hs'D : s' ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1)
    (hs'σ : Supports (↑s' : Set 𝔸) σr') (hs'q : Supports (↑s' : Set 𝔸) q')
    (hs'θ : ∀ a ∈ s', θ a ∈ Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1)
    (hround : RoundPool τz (θ • σr') σl)
    (hproph : Proph pre x')
    (hrest : BackPool (bdPerm pre) σl x' (θ • q'.1))
    (htbl : BackTbl (bdPerm pre) ∅ σl x' ((θ • q'.1).withTbl (θ • σr').toTbl))
    (hrestTbl : q'.1.toTbl = Tbl.nil)
    (hthPriv : x'.pool.th.dom ⊆ x'.priv)
    (hprodR : BigJoin (q'.1.part ((SSA.SC.Pool.Env.liberal M sem E F).part q'.2.2)) q'.1.slots q'.2.1)
    (htk : Disjoint (tkn g₁') x.env.free) :
    (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σl, Sum.inl x) acc
      (Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1, σl, Sum.inl x') ∧
    FwdAtW M sem E own G Rs F τz d θ pre gh x' (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q')
      (Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1, σl, Sum.inl x') :=
  proof_ftf_fwdAtW_own H hat hfit hrm hMv hF hB hFl hkind hst hna hj hjk hprod hsup hx' hsh hacc hN' hd hpool hpool' hout' hrestOut henv s' hs'D hs'σ hs'q hs'θ hround hproph hrest htbl hrestTbl hthPriv hprodR htk

/-- **The skeleton of a step `LzThr.own`**: the lazy move by `LzThr.own` (the data of the
constructor, at the state `x`) exists, and `FwdAt` holds after it at the renaming `θ`, given the real
move, the clauses that depend on the kind of the step (`s'` and what follows it), and the phase after
the result of the round is taken (`hpool`).  The clause `phase` comes from `backInv_thr_own`, `fitL`
from a part shown that does not change (`hsh`), `env`, `libFree` and `gFree` from an environment that
does not change (`henv`). -/
theorem ftf_fwdAt_own {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E fz own G Rs F τz d Jr)
    {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q}
    {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {z : Part 𝔸 W Fml} {acc : Bool}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z} {zl : Part 𝔸 W Fml}
    {σ₂' : Cfg 𝔸 S W Fml Y} {T₁ : Tbl 𝔸 W Fml} {k₀ k' r' g₁' : Part 𝔸 W Fml} {s₁ : 𝔸}
    {B' N' : Finset 𝔸}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
    (hfit : FitsAt sem σr q.2.1 z)
    (hrm : (Env.goOn M sem E F d).move q B N lb acc q')
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hF : Fits sem σr' q'.2.1)
    (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hFl : FitsAt sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) zl)
    (hkind : OwnKind x.pool x.priv s₁ T₁ k₀)
    (hst : Step M sem (x.pool.withTbl T₁) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) s₁ B' N' σ₂')
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      x.pool.pool.val s₁ ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hj : Join σ₂'.rest k₀ r') (hjk : Join x.park k₀ k')
    (hprod : BigJoin ((σ₂'.setRest r').part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env))
      (σ₂'.setRest r').slots g₁')
    (hsup : ∀ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x.pool →
      Supports (↑s₀ : Set 𝔸) T₁ ∧ supp k₀ ⊆ s₀)
    (hx' : x' = ⟨σ₂'.setRest r', g₁', x.env, x.wait, x.priv ∪ B', x.bound, x.seen ∪ B', k'⟩)
    (hsh : (SSA.Ve2a996fe.SC.Pool.LzSt.shown x') = (SSA.Ve2a996fe.SC.Pool.LzSt.shown x))
    (hacc : acc = true → F x.env.env) (hN' : N' ⊆ x.seen ∪ B')
    (hd : Disjoint B' (Dl ∪ supp (𝔸 := 𝔸) zl.1))
    (hpool : q.1.pool ≠ FMap.empty) (hpool' : q'.1.pool ≠ FMap.empty)
    (hout' : σr'.out = FMap.empty) (hrestOut : q'.1.out = FMap.empty)
    (henv : q'.2.2 = q.2.2)
    (s' : Finset 𝔸) (hs'D : s' ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1)
    (hs'σ : Supports (↑s' : Set 𝔸) σr') (hs'q : Supports (↑s' : Set 𝔸) q')
    (hs'θ : ∀ a ∈ s', θ a ∈ Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1)
    (hround : RoundPool τz (θ • σr') σl)
    (hproph : Proph pre x')
    (hrest : BackPool (bdPerm pre) σl x' (θ • q'.1))
    (htbl : BackTbl (bdPerm pre) ∅ σl x' ((θ • q'.1).withTbl (θ • σr').toTbl))
    (hrestTbl : q'.1.toTbl = Tbl.nil)
    (hdirty : ∀ (ℓ : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), x'.pool.lk.val ℓ = some (R, .free p) →
      ℓ ∉ x'.priv →
      ¬ Disjoint (MvLbl.node (.release ℓ p) : MvLbl 𝔸 W Fml Z).names (x'.wait ∪ x'.env.free) ∨
      (∃ (ℓ' : 𝔸) (R' : Fml) (p' : Part 𝔸 W Fml), ℓ' ∈ p.2.2.1.dom ∧ ℓ' ∉ x'.priv ∧
        x'.pool.lk.val ℓ' = some (R', .free p')) ∨
      ¬ Disjoint (tkn p) (tkn x'.park))
    (hthPriv : x'.pool.th.dom ⊆ x'.priv)
    (hprodR : BigJoin (q'.1.part ((SSA.SC.Pool.Env.liberal M sem E F).part q'.2.2)) q'.1.slots q'.2.1)
    (htk : Disjoint (tkn g₁') x.env.free) :
    (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σl, Sum.inl x) acc
      (Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1, σl, Sum.inl x') ∧
    FwdAt M sem E own G Rs F τz d θ pre gh x' (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q')
      (Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1, σl, Sum.inl x') :=
  proof_ftf_fwdAt_own H hat hfit hrm hMv hF hB hFl hkind hst hna hj hjk hprod hsup hx' hsh hacc hN' hd hpool hpool' hout' hrestOut henv s' hs'D hs'σ hs'q hs'θ hround hproph hrest htbl hrestTbl hdirty hthPriv hprodR htk

end

end SSA.Vf590ad4c.SC.Pool

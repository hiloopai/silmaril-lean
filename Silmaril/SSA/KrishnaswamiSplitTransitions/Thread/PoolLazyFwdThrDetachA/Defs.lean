module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdThrDetachA.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrFork.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrBase.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdStepSel.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrDetachA.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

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

/-- **The data of a `detach` by a thread of the rest**, as the three cases use it: the relation before,
the real move taken apart (the thread `s` of the real rest detaches `a`, whose entry `(Q, e)` is in the
real table of the pool), and what follows from it on the lazy side: the thread `μ s` of the lazy rest,
with `μ = (bdPerm pre)⁻¹ * θ`, detaches `μ a`, which the bindings to come fix and which `θ` gives `a`;
and a support of the real state after whose names are known on the lazy side. -/
structure FtdCtx (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (D : Finset 𝔸) (σr : Cfg 𝔸 S W Fml Zr)
    (ρ : Cfg 𝔸 S W Fml Y) (ga ga' : Part 𝔸 W Fml) (o : LibSt 𝔸 S W Fml Y E.Q) (z : Part 𝔸 W Fml)
    (acc : Bool) (Dl : Finset 𝔸) (σl : Cfg 𝔸 S W Fml Z) (zl : Part 𝔸 W Fml) (s a : 𝔸)
    (κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R Y)
    (p p' : Part 𝔸 W Fml) (Q : Fml) (e : ThrE (Part 𝔸 W Fml)) (μ : FinPerm 𝔸) : Prop where
  H : FwdHyp M sem E fz own G Rs F τz d Jr
  hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x)
  hfit : FitsAt sem σr ga z
  hacc : acc = true → F o.env
  hFl : FitsAt sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) zl
  hb : BsThr M sem (SSA.SC.Pool.Env.liberal M sem E F) (ρ, ga, o) ∅ ∅ (.node (.detach a))
    (ρ.setThr s (κ PUnit.unit) p', ga', o)
  hMv : Move sem σr ga (.node (.detach a)) (σr.withTbl (σr.toTbl.thDel a)) ga'
  hF : Fits sem (σr.withTbl (σr.toTbl.thDel a)) ga'
  ht : ρ.pool.val s = some (Tree.node ⟨.inr .detach, a⟩ κ, p)
  hj₀ : Join p' (hdl W a Q) p
  hsemQ : ∀ pq ∈ sem Q, pq = emp
  hth : σr.th.val a = some (Q, e)
  hpart : e.part = emp
  hbj : BigJoin ((ρ.setThr s (κ PUnit.unit) p').part ((SSA.SC.Pool.Env.liberal M sem E F).part o))
    (ρ.setThr s (κ PUnit.unit) p').slots ga'
  ho : (ρ.setThr s (κ PUnit.unit) p').out = FMap.empty
  hpool : ρ.pool ≠ FMap.empty
  hpool' : (ρ.setThr s (κ PUnit.unit) p').pool ≠ FMap.empty
  hout' : (σr.withTbl (σr.toTbl.thDel a)).out = FMap.empty
  hI : BackInv sem own G gh Dl σl (LzSt.noFree x) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) (E.part x.env.env)
  hbdμ : bdPerm pre * μ = θ
  htx : x.pool.pool.val (μ s) =
    some (Tree.node ⟨.inr .detach, μ a⟩ (fun r => μ • κ (μ⁻¹ • r)), μ • p)
  hjμ : Join (μ • p') (hdl W (μ a) (μ • Q)) (μ • p)
  hbda : bdPerm pre (μ a) = μ a
  hθa : θ a = μ a
  hmem : μ a ∈ tkn x.prod
  hnames : ∃ s' : Finset 𝔸, s' ⊆ D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1 ∧
    Supports (↑s' : Set 𝔸) (σr.withTbl (σr.toTbl.thDel a)) ∧
    Supports (↑s' : Set 𝔸)
      ((ρ.setThr s (κ PUnit.unit) p', ga', o) : (Env.goOn M sem E F d).Q) ∧
    ∀ b ∈ s', θ b ∈ Dl ∪ ∅ ∪ supp (𝔸 := 𝔸) zl.1

end

end SSA.Vf590ad4c.SC.Pool

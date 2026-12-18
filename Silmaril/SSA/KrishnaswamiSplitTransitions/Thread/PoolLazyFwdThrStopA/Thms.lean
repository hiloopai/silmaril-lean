module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdThrStopA.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrFork.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrBase.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdHeapInv.Thms
public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwd.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackHeap.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackShared.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdHeapInvA.Thms
import Silmaril.Proofs.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrStopA

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrStopA.lean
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

/-- **The thread of the lazy rest that stops**: the real thread `s` of the rest is the thread `θ s` of the
lazy rest, a name that the bindings to come fix, at the tree and the part renamed by
`μ = (bdPerm pre)⁻¹ * θ`, with the run token renamed; the result of the round is taken, and the
invariants of the lazy side hold. -/
theorem fts_ctx {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr}
    {ρ : Cfg 𝔸 S W Fml Y} {ga : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    {s : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q : Fml}
    (ht : ρ.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (htok : ρ.tok.val s = some Q) :
    ρ.pool ≠ FMap.empty ∧ σr.out = FMap.empty ∧
    BackInv (Q := E.Q) sem own G gh Dl σl (LzSt.noFree x) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)
      (E.part x.env.env) ∧
    bdPerm pre (θ s) = θ s ∧ ((bdPerm pre)⁻¹ * θ) s = θ s ∧
    x.pool.pool = ((bdPerm pre)⁻¹ * θ) • ρ.pool ∧ x.pool.tok = ((bdPerm pre)⁻¹ * θ) • ρ.tok ∧
    x.pool.pool.val (θ s) = some (Tree.node ⟨.inr .stop, PUnit.unit⟩
      (fun r => ((bdPerm pre)⁻¹ * θ) • κ (((bdPerm pre)⁻¹ * θ)⁻¹ • r)),
      ((bdPerm pre)⁻¹ * θ) • p) ∧
    x.pool.tok.val (θ s) = some (((bdPerm pre)⁻¹ * θ) • Q) :=
  proof_fts_ctx hat ht htok

/-- **A `stop` of a thread of the rest that the rest forked** (its id is of `priv`).  The lazy answer is
`LzThr.own` (plain): the thread stops in the own table, in the entry if it has one (`Step.stop`), to the
rest slot if not (`Step.stopRest`, it was detached).  The run token that goes is at a name of `priv`, so
the part shown does not change, and the move is quiet. -/
theorem fts_priv {fz : Z → Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E fz own G Rs F τz d Jr)
    {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr}
    {ρ ρ' : Cfg 𝔸 S W Fml Y} {ga ga' : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    {z : Part 𝔸 W Fml} {acc : Bool} {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    {s : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q : Fml}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    (hfit : FitsAt sem σr ga z)
    (hb : BsThr M sem (SSA.SC.Pool.Env.liberal M sem E F) (ρ, ga, o) ∅ ∅ (.node (.stop s p)) (ρ', ga', o))
    (hacc : acc = true → F o.env)
    (hMv : Move sem σr ga (.node (.stop s p)) σr' ga') (hF : Fits sem σr' ga')
    (ho : ρ'.out = FMap.empty) (hkp : ρ'.pool ≠ FMap.empty) (ho' : σr'.out = FMap.empty)
    (ht : ρ.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (htok : ρ.tok.val s = some Q) (hpQ : p ∈ sem Q)
    (hpriv : θ s ∈ x.priv) :
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1, σr', (ρ', ga', o))
      (Dl, σl, Sum.inl x) :=
  proof_fts_priv H hat hfit hb hacc hMv hF ho hkp ho' ht htok hpQ hpriv

end

end SSA.Vf590ad4c.SC.Pool

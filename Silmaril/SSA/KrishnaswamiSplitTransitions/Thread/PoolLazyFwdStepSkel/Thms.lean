module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdStepSkel.Thms
public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepHeap.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdStepLem.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreKeep.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackInvStep.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdKey.Thms
public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwdPriv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdStepSkel

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepSkel.lean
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

/-- **The relation after a step of the pool of the round**, with a support `s'` of the real pool after
the step whose names, renamed, the lazy side knows after it;, at the same renaming, the same `pre` and
the same state of the rest layer, with the ghost of the step of the lazy pool: from the relation
before, the two steps, and the clauses that depend on the kind of the step. -/
theorem fwdAt_step_names {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E fz own G Rs F τz d Jr)
    {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {q : (Env.goOn M sem E F d).Q} {t : 𝔸}
    {B N : Finset 𝔸} {z : Part 𝔸 W Fml}
    {Dl : Finset 𝔸} {σl σl' : Cfg 𝔸 S W Fml Z} {tl : 𝔸} {Bl Nl : Finset 𝔸} {zl : Part 𝔸 W Fml}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
    (hF : FitsAt sem σr ((Env.goOn M sem E F d).part q) z)
    (hs : Step M sem σr ((Env.goOn M sem E F d).part q) t B N σr')
    (hd : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hFl : FitsAt sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) zl) (hsl : Step M sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) tl Bl Nl σl')
    (hdl : Disjoint Bl (Dl ∪ supp (𝔸 := 𝔸) zl.1))
    (hsafe : SafeActs M σl) (hout : q.1.pool ≠ FMap.empty → σr'.out = FMap.empty)
    (s' : Finset 𝔸) (hs'D : s' ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1)
    (hs'σ : Supports (↑s' : Set 𝔸) σr')
    (hs'θ : ∀ a ∈ s', θ a ∈ Dl ∪ Nl ∪ supp (𝔸 := 𝔸) zl.1)
    (hround : RoundPool τz (θ • σr') σl')
    (hrest : BackPool (bdPerm pre) σl' x (θ • q.1))
    (htbl : BackTbl (bdPerm pre) ∅ σl' x ((θ • q.1).withTbl (θ • σr').toTbl)) :
    FwdAt M sem E own G Rs F τz d θ pre
      (gh.made ((σl'.lk.dom ∪ σl'.th.dom) \ (σl.lk.dom ∪ σl.th.dom))) x
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q) (Dl ∪ Nl ∪ supp (𝔸 := 𝔸) zl.1, σl', Sum.inl x) :=
  proof_fwdAt_step_names H hat hF hs hd hFl hsl hdl hsafe hout s' hs'D hs'σ hs'θ hround hrest htbl

/-- **The relation after a step of the pool of the round**, at the same renaming, when the lazy side
knows the names that the real thread learns. -/
theorem fwdAt_step {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E fz own G Rs F τz d Jr)
    {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {q : (Env.goOn M sem E F d).Q} {t : 𝔸}
    {B N : Finset 𝔸} {z : Part 𝔸 W Fml}
    {Dl : Finset 𝔸} {σl σl' : Cfg 𝔸 S W Fml Z} {tl : 𝔸} {Bl Nl : Finset 𝔸} {zl : Part 𝔸 W Fml}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
    (hF : FitsAt sem σr ((Env.goOn M sem E F d).part q) z)
    (hs : Step M sem σr ((Env.goOn M sem E F d).part q) t B N σr')
    (hd : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hFl : FitsAt sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) zl) (hsl : Step M sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) tl Bl Nl σl')
    (hdl : Disjoint Bl (Dl ∪ supp (𝔸 := 𝔸) zl.1))
    (hsafe : SafeActs M σl) (hout : q.1.pool ≠ FMap.empty → σr'.out = FMap.empty)
    (hN : ∀ a ∈ N, θ a ∈ Dl ∪ Nl ∪ supp (𝔸 := 𝔸) zl.1)
    (hround : RoundPool τz (θ • σr') σl')
    (hrest : BackPool (bdPerm pre) σl' x (θ • q.1))
    (htbl : BackTbl (bdPerm pre) ∅ σl' x ((θ • q.1).withTbl (θ • σr').toTbl)) :
    FwdAt M sem E own G Rs F τz d θ pre
      (gh.made ((σl'.lk.dom ∪ σl'.th.dom) \ (σl.lk.dom ∪ σl.th.dom))) x
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q) (Dl ∪ Nl ∪ supp (𝔸 := 𝔸) zl.1, σl', Sum.inl x) :=
  proof_fwdAt_step H hat hF hs hd hFl hsl hdl hsafe hout hN hround hrest htbl

end

end SSA.Vf590ad4c.SC.Pool

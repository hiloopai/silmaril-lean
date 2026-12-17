module

public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBack.Thms
import Silmaril.Proofs.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackRun

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackRun.lean
   Revision 710257e12e8dac0ef061768bb347ce4983dafd56. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V710257e1.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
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

omit [Nominal 𝔸 Z] in
/-- The state of `E` in the target is that of the source (`BackLib.env`). -/
theorem LzBackT.env_eq {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {g : Part 𝔸 W Fml} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (h : LzBackT M sem E F fz bs gh D σ g x D' σ' x') : x'.env = x.env.env :=
  LzBackT.proof_env_eq h

/-- **The invariants of the source at every state of a sequence**, from what is to be shown of one
transition. -/
theorem backInv_of_seq (hI : BackInvOk M sem E own G Rs F)
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs F)).tr (f i) (f (i + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty)
    (hK : ∀ i, Known (Env.lazyOf M sem E G Rs F) (f i).1.1 (f i).1.2.1 (f i).1.2.2)
    (hsh : ∀ i, ShownAt M sem E G Rs F (f i).1.2.2)
    (hsafe : ∀ i, SafeActs M (f i).1.2.1)
    (h0 : BackInvAt M sem E own G Rs F (f 0)) : ∀ i, BackInvAt M sem E own G Rs F (f i) :=
  proof_backInv_of_seq hI htr hout hK hsh hsafe h0

/-- **The run of the target, from what is shown of one transition**, at the marking `False`.  A sequence
of states of the pool beside the lazy environment, with the ghost, with infinitely many marked moves;
no state has a result; the actions are safe; at each state the bindings to come are known, the names
are known, and the invariants of the source hold.  From a state of the target in the relation with the
first, the rest beside the liberal environment has a run with infinitely many marked moves.  (At the
marking `False` a marked move of the source gives a marked move of the target: the target has a step
for it only where the marking holds.) -/
theorem back_inf_of (hS : BackStepOk M sem E fz own G Rs (fun _ => False) bs)
    (hM : BackMoveOk M sem E fz own G Rs (fun _ => False) bs)
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs fun _ => False).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs fun _ => False)).tr (f i) (f (i + 1)))
    (hmk : ∀ i, ∃ j, i ≤ j ∧
      (bkSys M sem (Env.lazyOf M sem E G Rs fun _ => False)).move (f j) true (f (j + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (hsafe : ∀ i, SafeActs M (f i).1.2.1)
    (hpr : ∀ i, PrAt bs (lzOf (f i).1.2.2))
    (hK : ∀ i, @Known 𝔸 _ _ S W _ Fml _ Z _ _ _ (Env.lazyOf M sem E G Rs fun _ => False)
      (Env.lazyOfMulAction M sem E G Rs fun _ => False) (f i).1.1 (f i).1.2.1 (f i).1.2.2)
    (hsh : ∀ i, ShownAt M sem E G Rs (fun _ => False) (f i).1.2.2)
    (hInv : ∀ i, BackInvAt M sem E own G Rs (fun _ => False) (f i))
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (h0 : LzBackT M sem E (fun _ => False) fz bs (f 0).2 (f 0).1.1 (f 0).1.2.1
      ((Env.lazyOf M sem E G Rs fun _ => False).part (f 0).1.2.2) (lzOf (f 0).1.2.2) D' σ' x') :
    (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Inf (D', σ', x') :=
  proof_back_inf_of hS hM htr hmk hout hsafe hpr hK hsh hInv h0

/-- **The run of the target in which steps count, from what is shown of one transition.**  A sequence
of states of the pool beside the lazy environment, with the ghost, in which after every index there is
a step of the pool or a marked move, and at every state of which the state of `E` is in the marking
`F`; the rest as for `back_inf_of`.  From a state of the target in the relation with the first, the
rest beside the liberal environment has a run in which after every index there is a step or a marked
move: a step of the pool of the source is a move of the target, marked since `F` holds; a marked move of
the source is a step or a marked move of the target. -/
theorem back_live_of (hS : BackStepOk M sem E fz own G Rs F bs)
    (hM : BackMoveOk M sem E fz own G Rs F bs)
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs F)).tr (f i) (f (i + 1)))
    (hlv : ∀ i, ∃ j, i ≤ j ∧ ((bkSys M sem (Env.lazyOf M sem E G Rs F)).step (f j) (f (j + 1)) ∨
      (bkSys M sem (Env.lazyOf M sem E G Rs F)).move (f j) true (f (j + 1))))
    (hF : ∀ i, F (lzOf (f i).1.2.2).env.env)
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (hsafe : ∀ i, SafeActs M (f i).1.2.1)
    (hpr : ∀ i, PrAt bs (lzOf (f i).1.2.2))
    (hK : ∀ i, Known (Env.lazyOf M sem E G Rs F) (f i).1.1 (f i).1.2.1 (f i).1.2.2)
    (hsh : ∀ i, ShownAt M sem E G Rs F (f i).1.2.2)
    (hInv : ∀ i, BackInvAt M sem E own G Rs F (f i))
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (h0 : LzBackT M sem E F fz bs (f 0).2 (f 0).1.1 (f 0).1.2.1
      ((Env.lazyOf M sem E G Rs F).part (f 0).1.2.2) (lzOf (f 0).1.2.2) D' σ' x') :
    (V6807f849.Sys.live (sys M sem (SSA.SC.Pool.Env.liberal M sem E F))).Inf (D', σ', x') :=
  proof_back_live_of hS hM htr hlv hF hout hsafe hpr hK hsh hInv h0

end

end SSA.V710257e1.SC.Pool

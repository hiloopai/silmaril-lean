module

public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackStart.Defs
import Silmaril.Proofs.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackStart

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackStart.lean
   Revision 6807f84994b3fcea242231f64cc8f6ebc6d1246e. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V6807f849.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

/-- **(a) The invariants of the source hold at the first state**, with the empty ghost. -/
theorem BackStart.inv (H : BackHyp M sem E fz own G) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} (hS : BackStart M sem E own G Rs D σ x) :
    BackInvAt M sem E own G Rs ((D, σ, Sum.inl x), ⟨∅⟩) :=
  BackStart.proof_inv H hS

/-- **(b) A state of the target in the relation with the first state**, for every list of bindings that
is known at the first state.  The names known of the target are those of the source and the names that
are bound later; its names are known; the stand-ins that are not made are those of the old threads and
the names that are bound later and are not known in the source. -/
theorem BackStart.target (H : BackHyp M sem E fz own G) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} (hS : BackStart M sem E own G Rs D σ x)
    (hout : σ.out = FMap.empty) {bs : List (𝔸 × 𝔸)} (hP : PrAt bs x) :
    ∃ (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E fz bs ⟨∅⟩ D σ x.shown x (D ∪ (bs.map Prod.snd).toFinset) σ' x' ∧
      Known (SSA.SC.Pool.Env.liberal M sem E fun _ => False) (D ∪ (bs.map Prod.snd).toFinset) σ' x' ∧
      x'.free = x.env.free ∪ ((bs.map Prod.snd).toFinset \ D) :=
  BackStart.proof_target H hS hout hP

/-- **(b), with the form of the target**: the pool of the target is the pool of the rest renamed by
the bindings to come, with the table of the pool of the source; and the state of the liberal
environment of the target has the invariants that the next stage asks of it.  `hlo`: no thread of the
pool has a result among the results of the old threads. -/
theorem BackStart.target_ok {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (H : BackHyp M sem E fz own G) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (hS : BackStart M sem E own G Rs D σ x) (hout : σ.out = FMap.empty)
    (hlo : Disjoint σ.pool.dom x.env.pool.out.dom)
    {bs : List (𝔸 × 𝔸)} (hP : PrAt bs x) :
    ∃ x' : LibSt 𝔸 S W Fml Y E.Q,
      LzBackT M sem E fz bs ⟨∅⟩ D σ x.shown x (D ∪ (bs.map Prod.snd).toFinset)
        ((bdPerm bs • x.pool).withTbl σ.toTbl) x' ∧
      Known (SSA.SC.Pool.Env.liberal M sem E fun _ => False) (D ∪ (bs.map Prod.snd).toFinset)
        ((bdPerm bs • x.pool).withTbl σ.toTbl) x' ∧
      x'.free = x.env.free ∪ ((bs.map Prod.snd).toFinset \ D) ∧
      LibOk E G x' :=
  BackStart.proof_target_ok H hS hout hlo hP

/-- **The step back from the first state.**  From what the stage owes at the first state, and a run of
the pool beside the lazy environment with infinitely many marked moves in which no state has a result
or an action that faults from the part of its thread alone: there are a list of bindings and a state of
the target, in the relation with the first state, with its names known, from which the rest beside the
liberal environment has a run with infinitely many marked moves. -/
theorem back_inf_start (H : BackHyp M sem E fz own G) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} (hS : BackStart M sem E own G Rs D σ x)
    (hInf : (sys M sem (Env.lazyOf M sem E G Rs)).Inf (D, σ, Sum.inl x))
    (hout : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs)).Reach (D, σ, Sum.inl x) v →
      v.2.1.out = FMap.empty)
    (hsafe : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs)).Reach (D, σ, Sum.inl x) v →
      SafeActs M v.2.1) :
    ∃ (bs : List (𝔸 × 𝔸)) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
      PrAt bs x ∧
      LzBackT M sem E fz bs ⟨∅⟩ D σ x.shown x (D ∪ (bs.map Prod.snd).toFinset) σ' x' ∧
      Known (SSA.SC.Pool.Env.liberal M sem E fun _ => False) (D ∪ (bs.map Prod.snd).toFinset) σ' x' ∧
      x'.free = x.env.free ∪ ((bs.map Prod.snd).toFinset \ D) ∧
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Inf
        (D ∪ (bs.map Prod.snd).toFinset, σ', x') :=
  proof_back_inf_start H hS hInf hout hsafe

end

end SSA.V6807f849.SC.Pool

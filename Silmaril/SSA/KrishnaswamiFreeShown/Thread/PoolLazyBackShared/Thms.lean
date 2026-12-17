module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackCase.Thms
import Silmaril.Proofs.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackShared

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackShared.lean
   Revision e2a996fe3f3f08d3454da360d261b7ca5561746a. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Ve2a996fe.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (tk tk_join tk_hdl tk_cell tk_runTok tk_emp tk_eq_of_snd tk_subset_left tk_subset_right tk_subset_supp tk_subset_supp_part)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

variable {X : Type u} {Q : Type u} [MulAction (FinPerm 𝔸) Q]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- **The old threads have no run token at the id of a run token of the pool**, if the id is no entry
that the old threads or the rest made: the two tokens would both be in the whole of the source. -/
theorem old_tok_none {Q₀ : Type u} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q₀)} {g z gE : Part 𝔸 W Fml} {t : 𝔸} {Q : Fml}
    (hfit : FitsAt sem σ g z) (hg : g.2 = (LzSt.shown x).2)
    (hprod : BigJoin (x.pool.part (stripTok x.env.priv x.env.prod)) x.pool.slots x.prod)
    (hlib : BigJoin (x.env.pool.part gE) x.env.pool.slots x.env.prod)
    (htok : σ.tok.val t = some Q) (h1 : t ∉ x.env.priv) (h2 : t ∉ x.priv) :
    x.env.pool.tok.val t = none :=
  proof_old_tok_none hfit hg hprod hlib htok h1 h2

/-- **The names of the target**: the pool of the target is supported by the names known and the names
bound later, and the part of the liberal environment of the target by the names known. -/
theorem target_supports (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {pre : List (𝔸 × 𝔸)} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hP : Proph pre y)
    (hPool : BackPool (bdPerm pre) σ y σ') (hTbl : BackTbl (bdPerm pre) gh.Pc σ y σ')
    (hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ y.env (E.part y.env.env) x')
    (hInv : BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E F).part y.env)
      (E.part y.env.env))
    (hσD : Supports (↑D : Set 𝔸) σ) (hyD : Supports (↑D : Set 𝔸) y) :
    Supports (↑(D ∪ (pre.map Prod.snd).toFinset) : Set 𝔸) σ' ∧
      Supports (↑D : Set 𝔸) ((SSA.SC.Pool.Env.liberal M sem E F).part x') :=
  proof_target_supports H hP hPool hTbl hLib hInv hσD hyD

/-- The handle shown at a name that the rest did not make: that of the product. -/
theorem LzSt.shown_hdl {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) {n : 𝔸} (h : n ∉ x.priv) :
    (LzSt.shown x).2.1.val n = x.prod.2.1.val n :=
  LzSt.proof_shown_hdl x h

/-- The cell shown at a name that is no lock of the own table, and that the rest did not make. -/
theorem LzSt.shown_cell_out {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) {n : 𝔸}
    (h1 : n ∉ x.pool.lk.dom) (h2 : n ∉ x.priv) :
    (LzSt.shown x).2.2.1.val n = x.prod.2.2.1.val n :=
  LzSt.proof_shown_cell_out x h1 h2

/-- The tokens parked are in the product. -/
theorem BackInv.park_sub {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ x gL gE) : Sub x.park x.prod :=
  BackInv.proof_park_sub hI

/-- The permutation of the bindings to come fixes the names of the own table. -/
theorem BackInv.fix_own {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    {pre : List (𝔸 × 𝔸)} (hI : BackInv sem own G gh D σ x gL gE) (hP : Proph pre x) :
    (∀ ℓ, (bdPerm pre • x.pool).lk.val ℓ = (x.pool.lk.val ℓ).map (bdPerm pre • ·)) ∧
      (∀ a, (bdPerm pre • x.pool).th.val a = (x.pool.th.val a).map (bdPerm pre • ·)) :=
  BackInv.proof_fix_own hI hP

end

end SSA.Ve2a996fe.SC.Pool

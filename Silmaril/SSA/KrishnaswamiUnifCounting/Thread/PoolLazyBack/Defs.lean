module

public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBack.lean
   Revision 710257e12e8dac0ef061768bb347ce4983dafd56. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V710257e1.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
open scoped Pointwise ProdAlg

export _root_.SSA.V292a0645.SC.Pool (BackHyp HeapOk LzThr lazy_move_made rest_move_keeps rest_part_start supports_lzOf)

export _root_.SSA.V2a3fbcd1.SC.Pool (BackPool LzBd LzPub LzSt OwnKind SafeActs bdPerm bdPerm_apply_of lib_part_supports lzOf part_emp_of_gone supp_fst_subset_part tkn tkn_subset_of_join)

export _root_.SSA.V2e3b0cdc.SC.Pool (LibJoin LibJoinOk LibMg)

export _root_.SSA.V35c1ddb8.SC.Pool (BackLib BackTbl LIx PrAt Proph RIx bdPerm_append_one bdPerm_mem bigJoin_fst cell_free_after cells_at cells_at_of_ne cells_at_runTok cells_join_runTok held_false_of_ojoin map_swap_of_fixes smul_bind_fz tkn_smul tkn_subset_of_supports union_emp_supp_eq)

export _root_.SSA.V4648594c.SC.Pool (BkGh BkStep bkSys)

export _root_.SSA.V6807f849.SC.Pool (BackInv CellFree LibJoinX LibOk MgRel Spl TblMg TokEq bdPerm_seen cell_full_excl cell_held_of_join fits_gone_tgt fits_stop_tgt hdl_clash hdl_excl hdl_sub' hdls_at heap_cover_lib heap_cover_tgt heap_old heap_rst heap_src held_clash held_of_ojoin held_sub join_4 join_tokEq libJoinX_step libJoin_atBot mem_tkn_cell mem_tkn_hdl ojoin_held old_tok_none orElse_erase orElse_erase_map part_emp_of_stop part_fst_supp part_tok_dom phantom_congr rhs_lk_eq rhs_th_eq snd_join_eq stripTok_eq_of_disjoint stripTok_eq_of_join stripTok_erase_run stripTok_join stripTok_mono stripTok_of_disjoint stripTok_runTok stripTok_run_of stripTok_union stripTok_union_fresh sub_of_slot supp_snd_subset supp_tok_join supp_tok_left tkn_cell tkn_emp tkn_hdl tkn_join tkn_mono tkn_runTok tkn_subset_supp tkn_subset_supp_snd transfer_move transfer_step unstrip_join whole_fst)

namespace BackHyp
export _root_.SSA.V292a0645.SC.Pool.BackHyp (mk)
end BackHyp

namespace BackInv
export _root_.SSA.V6807f849.SC.Pool.BackInv (fix_own mk park_sub seenD seenEnv seenG)
end BackInv

namespace BackLib
export _root_.SSA.V35c1ddb8.SC.Pool.BackLib (mk supports_pool)
end BackLib

namespace BackLib
export _root_.SSA.V6807f849.SC.Pool.BackLib (split)
end BackLib

namespace BackPool
export _root_.SSA.V2a3fbcd1.SC.Pool.BackPool (mk)
end BackPool

namespace BackTbl
export _root_.SSA.V35c1ddb8.SC.Pool.BackTbl (mk)
end BackTbl

namespace BackTbl
export _root_.SSA.V6807f849.SC.Pool.BackTbl (update)
end BackTbl

namespace BkGh
export _root_.SSA.V4648594c.SC.Pool.BkGh (made made_empty mk)
end BkGh

namespace BkStep
export _root_.SSA.V4648594c.SC.Pool.BkStep (mk)
end BkStep

namespace CellFree
export _root_.SSA.V6807f849.SC.Pool.CellFree (bigJoin emp join of_sub of_sub_none)
end CellFree

namespace Cfg
export _root_.SSA.V2a3fbcd1.SC.Pool.Cfg (join_of_lkDel join_of_thDel_setRest)
end Cfg

namespace Cfg
export _root_.SSA.V35c1ddb8.SC.Pool.Cfg (part_tok_fst)
end Cfg

namespace Cfg
export _root_.SSA.V6807f849.SC.Pool.Cfg (bj_comp bj_decomp fresh_of_supports prod_stopRest prod_stop_out prod_stop_own)
end Cfg

namespace Env
export _root_.SSA.V292a0645.SC.Pool.Env (lazy lazyMulAction rest restMulAction)
end Env

namespace Env.Conf
export _root_.SSA.V292a0645.SC.Pool.Env.Conf (lazy rest)
end Env.Conf

namespace Env.Named
export _root_.SSA.V292a0645.SC.Pool.Env.Named (lazy rest)
end Env.Named

namespace FMap
export _root_.SSA.V2a3fbcd1.SC.Pool.FMap (cells_cancel eq_empty_of_dom join_without)
end FMap

namespace FMap
export _root_.SSA.V35c1ddb8.SC.Pool.FMap (smul_eq_of_apply smul_val_fix smul_val_of_fix val_apply_of_fix)
end FMap

namespace FMap
export _root_.SSA.V6807f849.SC.Pool.FMap (pick pick_val smul_val_fixed supports_of_vals without_insert without_of_disjoint without_union)
end FMap

namespace LIx
export _root_.SSA.V35c1ddb8.SC.Pool.LIx (fam old rst src)
end LIx

namespace LIx
export _root_.SSA.V6807f849.SC.Pool.LIx (toR)
end LIx

namespace Lbl
export _root_.SSA.V292a0645.SC.Pool.Lbl (ent)
end Lbl

namespace Lbl
export _root_.SSA.V6807f849.SC.Pool.Lbl (TouchesLk gv isLk takes)
end Lbl

namespace LibJoin
export _root_.SSA.V2e3b0cdc.SC.Pool.LibJoin (mk)
end LibJoin

namespace LibJoin
export _root_.SSA.V6807f849.SC.Pool.LibJoin (whole)
end LibJoin

namespace LibJoinX
export _root_.SSA.V6807f849.SC.Pool.LibJoinX (mk)
end LibJoinX

namespace LibMg
export _root_.SSA.V2e3b0cdc.SC.Pool.LibMg (mk)
end LibMg

namespace LibMg
export _root_.SSA.V6807f849.SC.Pool.LibMg (mgRel spl)
end LibMg

namespace LibOk
export _root_.SSA.V6807f849.SC.Pool.LibOk (mk)
end LibOk

namespace LockE
export _root_.SSA.V35c1ddb8.SC.Pool.LockE (part_of_isHeld)
end LockE

namespace LzBd
export _root_.SSA.V2a3fbcd1.SC.Pool.LzBd (conf made more one one_not_seen smul)
end LzBd

namespace LzBd
export _root_.SSA.V35c1ddb8.SC.Pool.LzBd (made_keeps wait_ssub)
end LzBd

namespace LzBd
export _root_.SSA.V6807f849.SC.Pool.LzBd (shown_tok)
end LzBd

namespace LzPub
export _root_.SSA.V2a3fbcd1.SC.Pool.LzPub (made rel smul stop)
end LzPub

namespace LzSt
export _root_.SSA.V2a3fbcd1.SC.Pool.LzSt (bind bind_smul bind_wait bind_wait_subset instMulAction instSMulFinPermOfMulActionOfArgOfRetOfNominal mk seen_subset shown shown_smul smul_def start supports_bind supports_iff)
end LzSt

namespace LzSt
export _root_.SSA.V35c1ddb8.SC.Pool.LzSt (bind_bound bind_made bind_wait_ssub disjoint_bind_wait fresh_of_supp mem_bind_wait shown_cell)
end LzSt

namespace LzSt
export _root_.SSA.V6807f849.SC.Pool.LzSt (bind_shown_tok shown_cell_out shown_hdl)
end LzSt

namespace LzThr
export _root_.SSA.V292a0645.SC.Pool.LzThr (grow known made made_eq out own resume smul)
end LzThr

namespace LzThr
export _root_.SSA.V2e3b0cdc.SC.Pool.LzThr (cont_start)
end LzThr

namespace MgRel
export _root_.SSA.V6807f849.SC.Pool.MgRel (dropOut dropThr dropTok libMg mk putOut setRest setThr setTok withTbl)
end MgRel

namespace Mix
export _root_.SSA.V6807f849.SC.Pool.Mix (supports)
end Mix

namespace NodeOf
export _root_.SSA.V6807f849.SC.Pool.NodeOf (bind)
end NodeOf

namespace OwnKind
export _root_.SSA.V2a3fbcd1.SC.Pool.OwnKind (deferRel deferStop destroy detach join plain smul)
end OwnKind

namespace PrAt
export _root_.SSA.V292a0645.SC.Pool.PrAt (of_move)
end PrAt

namespace PrAt
export _root_.SSA.V35c1ddb8.SC.Pool.PrAt (of_bd of_keeps unbind)
end PrAt

namespace Proph
export _root_.SSA.V35c1ddb8.SC.Pool.Proph (fix fix_smul mk)
end Proph

namespace RIx
export _root_.SSA.V35c1ddb8.SC.Pool.RIx (fam lib orest ph r0 srest tgt)
end RIx

namespace RIx
export _root_.SSA.V6807f849.SC.Pool.RIx (toL)
end RIx

namespace Spl
export _root_.SSA.V6807f849.SC.Pool.Spl (core_disj core_eq core_iff mk part_left part_of part_right prod_iff supports)
end Spl

namespace Step
export _root_.SSA.V6807f849.SC.Pool.Step (carryMg doms learnt)
end Step

namespace Sys.Inf
export _root_.SSA.V4648594c.SC.Pool.Sys.Inf (bk)
end Sys.Inf

namespace TAct
export _root_.SSA.V6807f849.SC.Pool.TAct (dom_sub ent_mem fit_frame lift mg prodAt retable strip tbl_eq th_ent_mem th_ent_none tokEq val_ne)
end TAct

namespace TblMg
export _root_.SSA.V6807f849.SC.Pool.TblMg (lkDel lkIns lk_of thDel thIns th_of)
end TblMg

namespace TokEq
export _root_.SSA.V6807f849.SC.Pool.TokEq (symm trans)
end TokEq

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M : Machine 𝔸 S W}

/-- **The relation of the way back, what it says of the target.**  The source: the names known `D`, the
pool `σ`, the part `g` that the lazy environment shows, the state `x` of its rest layer, the ghost `gh`.
The target: the names known `D'`, the pool `σ'` of the rest, and the state `x'` of the liberal
environment of `E`.  `bs` is the list of all the bindings of the run, `fz` reads a result of the pool of
the source at the type of the results of the rest.  The invariants of the source, `BackInv`, are not
part of it. -/
def LzBackT (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) (fz : Z → Y)
    (bs : List (𝔸 × 𝔸)) (gh : BkGh 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (g : Part 𝔸 W Fml)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q) : Prop :=
  ∃ pre : List (𝔸 × 𝔸), bs = pre ++ x.bound ∧ Proph pre x ∧
    BackPool (bdPerm pre) σ x σ' ∧ BackTbl (bdPerm pre) gh.Pc σ x σ' ∧
    BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ x.env (E.part x.env.env) x' ∧
    (∀ h z : W, Join h g.1 z → ∃ z', Join h (bdPerm pre • x.prod.1) z') ∧
    D' ⊆ D ∪ (bs.map Prod.snd).toFinset ∧
    Fits sem σ' ((SSA.SC.Pool.Env.liberal M sem E F).part x')

/-- **The relation of the way back, with the invariants of the source.**  The source: the names known `D`, the pool `σ`, the part `g` that
the lazy environment shows, the state `x` of its rest layer, the ghost `gh`.  The target: the names
known `D'`, the pool `σ'` of the rest, and the state `x'` of the liberal environment of `E`.  `bs` is the list
of all the bindings of the run, `fz` reads a result of the pool of the source at the type of the
results of the rest. -/
def LzBack (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (bs : List (𝔸 × 𝔸)) (gh : BkGh 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (g : Part 𝔸 W Fml)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q) : Prop :=
  ∃ pre : List (𝔸 × 𝔸), bs = pre ++ x.bound ∧ Proph pre x ∧
    BackPool (bdPerm pre) σ x σ' ∧ BackTbl (bdPerm pre) gh.Pc σ x σ' ∧
    BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ x.env (E.part x.env.env) x' ∧
    BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) (E.part x.env.env) ∧
    (∀ h z : W, Join h g.1 z → ∃ z', Join h (bdPerm pre • x.prod.1) z') ∧
    D' ⊆ D ∪ (bs.map Prod.snd).toFinset ∧
    Fits sem σ' ((SSA.SC.Pool.Env.liberal M sem E F).part x')

/-- The lazy environment of the stage: over the liberal environment of `E` marked at `F`, with the
stand-ins that are not made hidden, and a step of a thread of the rest marked where the state of `E` is
in `F`. -/
abbrev Env.lazyOf (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop) : SSA.Pool.Env 𝔸 W Fml Z :=
  Env.lazy M sem (SSA.SC.Pool.Env.liberal M sem E F) G
    (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs fun x => F x.env

instance Env.lazyOfMulAction (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop) :
    MulAction (FinPerm 𝔸) (Env.lazyOf M sem E G Rs F).Q :=
  Env.lazyMulAction M sem (SSA.SC.Pool.Env.liberal M sem E F) G
    (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs fun x => F x.env

/-- **The tokens of the part shown are those that the state shows.**  At a state of the rest layer it
says nothing.  At a middle state it says that the part that is shown has the tokens of the part of the
state after: the quiet move from the middle state asks it, so it holds at every state of a sequence in
which a move comes later. -/
def ShownAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (q : (Env.lazyOf M sem E G Rs F).Q) : Prop :=
  ((Env.lazyOf M sem E G Rs F).part q).2 = (lzOf q).shown.2

/-- The invariants of the source at a state of the system with the ghost. -/
def BackInvAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (v : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸) : Prop :=
  BackInv (Q := E.Q) sem own G v.2 v.1.1 v.1.2.1 (lzOf v.1.2.2)
    ((SSA.SC.Pool.Env.liberal M sem E F).part (lzOf v.1.2.2).env) (E.part (lzOf v.1.2.2).env.env)

/-- **What is to be shown of the source alone**: a transition of the system with the ghost, from a
state at which the names are known, the tokens of the part shown are those that the state shows and
the invariants hold, with no result before and after, keeps the invariants.  A proposition: it is
proved in `PoolLazyBackOk.lean` (`backInvOk`). -/
def BackInvOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop) : Prop :=
  ∀ v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸,
    (bkSys M sem (Env.lazyOf M sem E G Rs F)).tr v v' →
    Known (Env.lazyOf M sem E G Rs F) v.1.1 v.1.2.1 v.1.2.2 →
    ShownAt M sem E G Rs F v.1.2.2 → ShownAt M sem E G Rs F v'.1.2.2 → SafeActs M v.1.2.1 →
    v.1.2.1.out = FMap.empty → v'.1.2.1.out = FMap.empty →
    BackInvAt M sem E own G Rs F v → BackInvAt M sem E own G Rs F v'

/-- **What is to be shown of a step of the pool** beside the lazy environment: from a state of the target
in the relation, the target has one move to a state in the relation with the state after the step,
which may be marked where the state of `E` is in `F`.  The names of the source are known and its invariants hold, before the step and after it; the
tokens of the part shown are those that the state shows; the pool has no result before the step and
after it, its actions are safe, and the bindings to come are known at the state after. -/
def BackStepOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop) (bs : List (𝔸 × 𝔸)) : Prop :=
  ∀ (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (q : (Env.lazyOf M sem E G Rs F).Q) (gh : BkGh 𝔸)
    (v : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸)
    (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
    LzBackT M sem E F fz bs gh D σ ((Env.lazyOf M sem E G Rs F).part q) (lzOf q) D' σ' x' →
    BackInvAt M sem E own G Rs F ((D, σ, q), gh) →
    Known (Env.lazyOf M sem E G Rs F) D σ q →
    ShownAt M sem E G Rs F q →
    BkStep M sem (Env.lazyOf M sem E G Rs F) ((D, σ, q), gh) v →
    SafeActs M σ → σ.out = FMap.empty → v.1.2.1.out = FMap.empty → PrAt bs (lzOf v.1.2.2) →
    BackInvAt M sem E own G Rs F v →
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E F fz bs v.2 v.1.1 v.1.2.1 ((Env.lazyOf M sem E G Rs F).part v.1.2.2)
        (lzOf v.1.2.2) D'' σ'' x'' ∧
      ∀ acc : Bool, (acc = true → F x'.env) →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).move (D', σ', x') acc (D'', σ'', x'')

/-- **What is to be shown of a move of the lazy environment**: the target stays, and the move is not
marked; or it has a step, and the move is marked only where the state of `E` is in `F`; or it has a move
with the same mark.  At the state after, the tokens of the part shown are those that
the state shows. -/
def BackMoveOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop) (bs : List (𝔸 × 𝔸)) : Prop :=
  ∀ (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (q : (Env.lazyOf M sem E G Rs F).Q) (gh : BkGh 𝔸)
    (acc : Bool) (v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q)
    (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
    LzBackT M sem E F fz bs gh D σ ((Env.lazyOf M sem E G Rs F).part q) (lzOf q) D' σ' x' →
    BackInvAt M sem E own G Rs F ((D, σ, q), gh) →
    Known (Env.lazyOf M sem E G Rs F) D σ q →
    (sys M sem (Env.lazyOf M sem E G Rs F)).move (D, σ, q) acc v →
    σ.out = FMap.empty → v.2.1.out = FMap.empty → PrAt bs (lzOf v.2.2) →
    BackInvAt M sem E own G Rs F (v, gh) → ShownAt M sem E G Rs F v.2.2 →
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E F fz bs gh v.1 v.2.1 ((Env.lazyOf M sem E G Rs F).part v.2.2)
        (lzOf v.2.2) D'' σ'' x'' ∧
      ((acc = false ∧ (D'', σ'', x'') = (D', σ', x')) ∨
        ((sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).step (D', σ', x') (D'', σ'', x'') ∧
          (acc = true → F (lzOf q).env.env)) ∨
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).move (D', σ', x') acc (D'', σ'', x''))

end

end SSA.V710257e1.SC.Pool

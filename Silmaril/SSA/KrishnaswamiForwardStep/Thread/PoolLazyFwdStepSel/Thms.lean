module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepSel.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepSel

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepSel.lean
   Revision 15c66f83a0031b17f41e3aecef9629df9981d07f. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V15c66f83.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- The cell of a part that has a share of a cell: with its formula, held if the share is. -/
theorem cell_of_join_cell {p₀ p : Part 𝔸 W Fml} {ℓ : 𝔸} {cl : LCell Fml}
    (h : Join p₀ (cell W ℓ cl) p) :
    ∃ c, p.2.2.1.val ℓ = some c ∧ c.fml = cl.fml ∧ (cl.held = true → c.held = true) :=
  proof_cell_of_join_cell h

/-- The entries that the rest made are no entries of the lazy pool: before the result is taken the rest
made none; after, `BackInv.privApart`. -/
theorem fwd_priv_apart {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) :
    Disjoint x.priv (l.2.1.lk.dom ∪ l.2.1.th.dom) :=
  proof_fwd_priv_apart hat

/-- A handle in the part of a thread of a pool that fits is a thread of its table. -/
theorem th_of_part_hdl {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}
    (hF : FitsAt sem σ g z) {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {q q₀ : Part 𝔸 W Fml}
    (hs : σ.pool.val s = some (c, q)) {n : 𝔸} {Q : Fml} (hj : Join q₀ (hdl W n Q) q) :
    n ∈ σ.th.dom :=
  proof_th_of_part_hdl hF hs hj

/-- The bindings to come do not move an entry that the rest made: it is seen and no stand-in. -/
theorem fwd_priv_fixed {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) :
    ∀ a ∈ x.priv, bdPerm pre a = a :=
  proof_fwd_priv_fixed hat

/-- **The clause `tbl` after a change at a thread `n` that the real table reads off the lazy table**:
the two tables change at `n` alike, and are as they were elsewhere. -/
theorem backTbl_th {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸} {Pc : Finset 𝔸}
    {σ σ' : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y Q} {τ τ' : Cfg 𝔸 S W Fml Y}
    (h : BackTbl ρ Pc σ x τ) (n : 𝔸) (hsel : SelTh ρ Pc x n)
    (hl : σ'.lk = σ.lk) (hl' : τ'.lk = τ.lk)
    (ht : ∀ a, a ≠ n → σ'.th.val a = σ.th.val a) (ht' : ∀ a, a ≠ n → τ'.th.val a = τ.th.val a)
    (hn : τ'.th.val n = σ'.th.val n) : BackTbl ρ Pc σ' x τ' :=
  proof_backTbl_th h n hsel hl hl' ht ht' hn

/-- **The real table reads the lazy table at a thread that the step changes**, if the lazy table has
it: a private copy is kept by the step (`CopyKept`), and a handle parked is of no thread of the real
table. -/
theorem fwd_selTh' {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {q : (Env.goOn M sem E F d).Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
    (hck : CopyKept θ pre x σr σr') {n : 𝔸} (hnp : n ∉ x.priv)
    (hsome : (θ • σr).th.val n ≠ none) (hch : (θ • σr').th.val n ≠ (θ • σr).th.val n) :
    SelTh (bdPerm pre) ∅ x n :=
  proof_fwd_selTh' hat hck hnp hsome hch

/-- `fwd_selTh'`, for a thread of the lazy table. -/
theorem fwd_selTh {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {q : (Env.goOn M sem E F d).Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
    (hck : CopyKept θ pre x σr σr') {n : 𝔸} (hn : n ∈ σl.th.dom)
    (hsome : (θ • σr).th.val n ≠ none) (hch : (θ • σr').th.val n ≠ (θ • σr).th.val n) :
    SelTh (bdPerm pre) ∅ x n :=
  proof_fwd_selTh hat hck hn hsome hch

/-- **The real table reads the lazy table at a lock that the step changes**, if the lazy table has it:
a private copy that is free is kept by the step (`CopyKept`), and a cell parked is of no lock of the
real table. -/
theorem fwd_selLk {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {q : (Env.goOn M sem E F d).Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
    (hck : CopyKept θ pre x σr σr') {n : 𝔸} (hn : n ∈ σl.lk.dom)
    (hsome : (θ • σr).lk.val n ≠ none) (hch : (θ • σr').lk.val n ≠ (θ • σr).lk.val n) :
    SelLk (bdPerm pre) ∅ x n :=
  proof_fwd_selLk hat hck hn hsome hch

/-- The bindings to come do not move a thread of the own table: it is seen and no stand-in. -/
theorem fwd_own_fixed {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) :
    ∀ a ∈ x.pool.th.dom, bdPerm pre a = a :=
  proof_fwd_own_fixed hat

/-- A thread at which the real table reads the lazy table is no thread of the own table. -/
theorem fwd_notMem_own_th {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) {Pc : Finset 𝔸} {n : 𝔸}
    (hsel : SelTh (bdPerm pre) Pc x n) : n ∉ x.pool.th.dom :=
  proof_fwd_notMem_own_th hat hsel

/-- The clause `rest` after a change of the threads of the lazy table that are not of the own
table. -/
theorem BackPool.of_th_dom {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸}
    {σ σ' : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y Q} {τ : Cfg 𝔸 S W Fml Y}
    (h : BackPool ρ σ x τ) (hd : ∀ a ∈ x.pool.th.dom, (a ∈ σ'.th.dom ↔ a ∈ σ.th.dom)) :
    BackPool ρ σ' x τ :=
  BackPool.proof_of_th_dom h hd

/-- The real table is the lazy table at a lock where it reads it. -/
theorem backTbl_lk_read {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸} {Pc : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y Q} {τ : Cfg 𝔸 S W Fml Y}
    (h : BackTbl ρ Pc σ x τ) {m : 𝔸} (hsel : SelLk ρ Pc x m) : τ.lk.val m = σ.lk.val m :=
  proof_backTbl_lk_read h hsel

/-- The real table is the lazy table at a thread where it reads it. -/
theorem backTbl_th_read {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸} {Pc : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y Q} {τ : Cfg 𝔸 S W Fml Y}
    (h : BackTbl ρ Pc σ x τ) {n : 𝔸} (hsel : SelTh ρ Pc x n) : τ.th.val n = σ.th.val n :=
  proof_backTbl_th_read h hsel

omit [Infinite 𝔸] in
theorem lkIns_smul_self (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (ℓ : 𝔸)
    (e : Fml × LockE (Part 𝔸 W Fml)) : (π • T.lkIns ℓ e).lk.val (π ℓ) = some (π • e) :=
  proof_lkIns_smul_self π T ℓ e

omit [Infinite 𝔸] in
theorem lkDel_smul_self (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (ℓ : 𝔸) :
    (π • T.lkDel ℓ).lk.val (π ℓ) = none :=
  proof_lkDel_smul_self π T ℓ

omit [Infinite 𝔸] in
theorem thIns_smul_self (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (a : 𝔸)
    (e : Fml × ThrE (Part 𝔸 W Fml)) : (π • T.thIns a e).th.val (π a) = some (π • e) :=
  proof_thIns_smul_self π T a e

omit [Infinite 𝔸] in
theorem thDel_smul_self (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (a : 𝔸) :
    (π • T.thDel a).th.val (π a) = none :=
  proof_thDel_smul_self π T a

/-- No thread of the lazy pool has the name of an entry that the rest made. -/
theorem fwd_priv_pool {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) : Disjoint x.priv l.2.1.pool.dom :=
  proof_fwd_priv_pool hat

/-- No thread of the lazy pool has a handle parked. -/
theorem fwd_park_pool {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) :
    Disjoint x.park.2.1.dom l.2.1.pool.dom :=
  proof_fwd_park_pool hat

/-- **A thread of the lazy pool that the real table has not, the lazy table has not**: the real table
reads the lazy table there, or a private copy of a thread of the lazy table. -/
theorem fwd_th_none {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {q : (Env.goOn M sem E F d).Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
    {n : 𝔸} (hp : n ∈ σl.pool.dom) (hnone : (θ • σr).th.val n = none) : σl.th.val n = none :=
  proof_fwd_th_none hat hp hnone

end

end SSA.V15c66f83.SC.Pool

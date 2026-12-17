module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepTbl.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepTbl

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepTbl.lean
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
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X X' : Type u}

omit [Infinite 𝔸] in
theorem mem_tblEnv_lock {σ : Cfg 𝔸 S W Fml X} {ℓ : 𝔸} :
    Slot.lock ℓ ∈ σ.slots.filter (fun i => slotTblEnv i) ↔ ∃ e, σ.lk.val ℓ = some e :=
  proof_mem_tblEnv_lock

omit [Infinite 𝔸] in
theorem mem_tblEnv_ent {σ : Cfg 𝔸 S W Fml X} {a : 𝔸} :
    Slot.ent a ∈ σ.slots.filter (fun i => slotTblEnv i) ↔ ∃ e, σ.th.val a = some e :=
  proof_mem_tblEnv_ent

omit [Infinite 𝔸] in
theorem not_mem_tblEnv {σ : Cfg 𝔸 S W Fml X} {i : Slot 𝔸} (hi : slotTblEnv i = false) :
    i ∉ σ.slots.filter (fun i => slotTblEnv i) :=
  proof_not_mem_tblEnv hi

/-- **The clause `heap` after a change of the two tables** at the locks of `Lm` and the threads of
`Ta`, at which the two tables are the same before and after. -/
theorem heapRel_tbl {σa σa' : Cfg 𝔸 S W Fml X} {σb σb' : Cfg 𝔸 S W Fml X'}
    {ga gb : Part 𝔸 W Fml} (Lm Ta : Finset 𝔸)
    (hla : ∀ ℓ ∉ Lm, σa'.lk.val ℓ = σa.lk.val ℓ) (hlb : ∀ ℓ ∉ Lm, σb'.lk.val ℓ = σb.lk.val ℓ)
    (hta : ∀ a ∉ Ta, σa'.th.val a = σa.th.val a) (htb : ∀ a ∉ Ta, σb'.th.val a = σb.th.val a)
    (hl' : ∀ ℓ ∈ Lm, σa'.lk.val ℓ = σb'.lk.val ℓ) (hl : ∀ ℓ ∈ Lm, σa.lk.val ℓ = σb.lk.val ℓ)
    (ht' : ∀ a ∈ Ta, σa'.th.val a = σb'.th.val a) (ht : ∀ a ∈ Ta, σa.th.val a = σb.th.val a)
    (h : HeapRel σa ga σb gb) : HeapRel σa' ga σb' gb :=
  proof_heapRel_tbl Lm Ta hla hlb hta htb hl' hl ht' ht h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X X' : Type u}

variable {Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z]

/-- The real table reads the lazy table at a lock `m` that the rest did not make, if the real table
has it held. -/
theorem backTbl_sel_lk {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸} {Pc : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y Q} {τ : Cfg 𝔸 S W Fml Y}
    (h : BackTbl ρ Pc σ x τ) {m : 𝔸} {R : Fml} (hm : m ∉ x.priv)
    (hτ : τ.lk.val m = some (R, .held)) : SelLk ρ Pc x m :=
  proof_backTbl_sel_lk h hm hτ

/-- **The clause `tbl` after a change at a lock `m` that the real table reads off the lazy table**: the
two tables change at `m` alike, and are as they were elsewhere. -/
theorem backTbl_lk {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸} {Pc : Finset 𝔸}
    {σ σ' : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y Q} {τ τ' : Cfg 𝔸 S W Fml Y}
    (h : BackTbl ρ Pc σ x τ) (m : 𝔸) (hsel : SelLk ρ Pc x m)
    (hl : ∀ ℓ, ℓ ≠ m → σ'.lk.val ℓ = σ.lk.val ℓ) (hl' : ∀ ℓ, ℓ ≠ m → τ'.lk.val ℓ = τ.lk.val ℓ)
    (hm : τ'.lk.val m = σ'.lk.val m) (hth : σ'.th = σ.th) (hth' : τ'.th = τ.th) :
    BackTbl ρ Pc σ' x τ' :=
  proof_backTbl_lk h m hsel hl hl' hm hth hth'

/-- The clause `rest` depends on the lazy pool only through the threads of its table. -/
theorem BackPool.of_th {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸}
    {σ σ' : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y Q} {τ : Cfg 𝔸 S W Fml Y}
    (h : BackPool ρ σ x τ) (hth : σ'.th = σ.th) : BackPool ρ σ' x τ :=
  BackPool.proof_of_th h hth

/-- **A cell in the part of a thread of a pool that fits is a cell of a lock of its table**, with the
formula of the cell, held if the cell is. -/
theorem lk_of_part_cell {σ : Cfg 𝔸 S W Fml X} {sem : Fml → Set (Part 𝔸 W Fml)}
    {g z : Part 𝔸 W Fml} (hF : FitsAt sem σ g z) {s : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {q : Part 𝔸 W Fml} (hs : σ.pool.val s = some (c, q))
    {n : 𝔸} {cc : LCell Fml} (hq : q.2.2.1.val n = some cc) :
    ∃ e : LockE (Part 𝔸 W Fml), σ.lk.val n = some (cc.fml, e) ∧
      (cc.held = true → e.isHeld = true) :=
  proof_lk_of_part_cell hF hs hq

end

end SSA.V15c66f83.SC.Pool

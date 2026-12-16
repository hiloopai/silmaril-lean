module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawAhead.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolSide.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolThSet.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See NOTICES/KrishnaswamiSSA. -/

/-!
# A step of a pool, on a table with another entry of a thread (theorems.md (L2))

A law of threads relates two pools whose tables differ at the entry of one thread `a`: one of
the pools has joined, detached or forked it and the other has not.  A thread whose part has no
handle of `a`, and which is not `a`, does not look at that entry: its step is a step on the other
table.  This is `Step.carry` of `Thread/PoolCarry.lean`, for two tables.

* `Tbl.thSet T a o`: the table with the entry `o` of the thread `a`, or with none.
* `Lbl.thrOf`: the thread that a node is at.
* `TAct.thSet`, `EAct.thSet`: **a node that is not at `a`** is done in the same way on the table whose
  entry of `a` is `o`, and it leaves the entry of `a` as it was.
* `CarriesTh R ok a o`: the relation `R` between pools is kept when the table changes in both, to a
  table and to that table with the entry `o` of `a`; and when a thread, a run token or a result that
  is `ok` is put in both, or leaves both.
* `Step.carry_th`: **a step of a thread, in a pool whose table has the entry `o` of `a`.**  The wholes
  of the two pools have the same state of the model.
* `no_hdl_of_join`: a part that composes with a part with the handle of `a` has no handle of `a`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

/-! ## The table with another entry of a thread -/

/-- The thread that a node is at. -/
def Lbl.thrOf : Lbl 𝔸 W Fml → Option 𝔸
  | .fork a _ => some a
  | .stop a _ => some a
  | .join a _ => some a
  | .detach a => some a
  | _ => none

/-- The table with the entry `o` of the thread `a`, or with none. -/
def Tbl.thSet (T : Tbl 𝔸 W Fml) (a : 𝔸) : Option (Fml × ThrE (Part 𝔸 W Fml)) → Tbl 𝔸 W Fml
  | none => T.thDel a
  | some e => T.thIns a e

namespace Tbl

variable {T : Tbl 𝔸 W Fml} {a b : 𝔸}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem thSet_val_of_ne (hne : b ≠ a) (o : Option (Fml × ThrE (Part 𝔸 W Fml))) :
    (T.thSet a o).th.val b = T.th.val b := by
  cases o with
  | none => exact FMap.val_erase_of_ne _ hne
  | some e => exact FMap.val_insert_of_ne _ hne _

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem thSet_val_self (o : Option (Fml × ThrE (Part 𝔸 W Fml))) : (T.thSet a o).th.val a = o := by
  cases o with
  | none => exact FMap.val_erase_self _ _
  | some e => exact FMap.val_insert_self _ _ _

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem thSet_lk (o : Option (Fml × ThrE (Part 𝔸 W Fml))) : (T.thSet a o).lk = T.lk := by
  cases o <;> rfl

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem thSet_thIns (hne : b ≠ a) (o : Option (Fml × ThrE (Part 𝔸 W Fml)))
    (e : Fml × ThrE (Part 𝔸 W Fml)) : (T.thIns b e).thSet a o = (T.thSet a o).thIns b e := by
  cases o with
  | none => exact Tbl.thDel_thIns_comm hne e
  | some e' => exact Tbl.thIns_comm hne e e'

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem thSet_thDel (hne : b ≠ a) (o : Option (Fml × ThrE (Part 𝔸 W Fml))) :
    (T.thDel b).thSet a o = (T.thSet a o).thDel b := by
  cases o with
  | none => exact Tbl.thDel_comm b a
  | some e' => exact (Tbl.thDel_thIns_comm hne.symm e').symm

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem thSet_lkIns (o : Option (Fml × ThrE (Part 𝔸 W Fml))) (ℓ : 𝔸)
    (e : Fml × LockE (Part 𝔸 W Fml)) : (T.lkIns ℓ e).thSet a o = (T.thSet a o).lkIns ℓ e := by
  cases o <;> rfl

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem thSet_lkDel (o : Option (Fml × ThrE (Part 𝔸 W Fml))) (ℓ : 𝔸) :
    (T.lkDel ℓ).thSet a o = (T.thSet a o).lkDel ℓ := by
  cases o <;> rfl

end Tbl

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-! ## A relation that steps keep, between pools with two tables -/

/-- The relation `R` between pools is kept when the table changes in both, to a table whose entry
of `a` is that of the first pool and to that table with the entry `o` of `a`; and when a thread, a
run token or a result that is `ok` is put in both, or leaves both. -/
structure CarriesTh (R : Cfg 𝔸 S W Fml X → Cfg 𝔸 S W Fml X → Prop) (ok : 𝔸 → Prop) (a : 𝔸)
    (o : Option (Fml × ThrE (Part 𝔸 W Fml))) : Prop where
  /-- the table -/
  tbl : ∀ {σ τ : Cfg 𝔸 S W Fml X} (T : Tbl 𝔸 W Fml), R σ τ → T.th.val a = σ.th.val a →
    R (σ.withTbl T) (τ.withTbl (T.thSet a o))
  /-- a thread is put -/
  setThr : ∀ {σ τ : Cfg 𝔸 S W Fml X} {s : 𝔸} (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml), R σ τ → ok s → R (σ.setThr s c p) (τ.setThr s c p)
  /-- a thread leaves -/
  dropThr : ∀ {σ τ : Cfg 𝔸 S W Fml X} {s : 𝔸}, R σ τ → ok s → R (σ.dropThr s) (τ.dropThr s)
  /-- a result is put -/
  putOut : ∀ {σ τ : Cfg 𝔸 S W Fml X} {s : 𝔸} (x : X) (p : Part 𝔸 W Fml), R σ τ → ok s →
    R (σ.putOut s x p) (τ.putOut s x p)
  /-- a run token is put -/
  setTok : ∀ {σ τ : Cfg 𝔸 S W Fml X} {s : 𝔸} (Q : Fml), R σ τ → ok s →
    R (σ.setTok s Q) (τ.setTok s Q)
  /-- a run token leaves -/
  dropTok : ∀ {σ τ : Cfg 𝔸 S W Fml X} {s : 𝔸}, R σ τ → ok s → R (σ.dropTok s) (τ.dropTok s)

end Pool

end SSA

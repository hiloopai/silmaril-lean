module

public import Silmaril.SSA.Krishnaswami.Thread.PoolParts.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDNames.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TokSmul.Thms
public import Mathlib.Algebra.Group.Action.Option

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolNom.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The names of a pool (model 5.10, "The environment invents no name")

The permutations act on a pool and on what is beside it, and the steps and the moves are carried
by them.

* `FMap.instMulAction`: the action on a finite map whose cells have an action.  `FMap.dom_subset_of_supports`,
  `FMap.supports_val`: a support of a map has its domain, and supports its cells.
* The actions on `LockE`, `ThrE`, `Tbl`, `Cfg`, `Slot`, `Lbl` and `MvLbl`, with the operations on tables and
  pools (`Tbl.smul_thIns`, `Cfg.smul_setThr`, and so on).
* `MvLbl.given`: the names that the pool gives in a move: the id, the result and the part of a `cont`, the
  part of a `join`, of an `acquire` and of a `destroy`.
* `BigJoin.smul`, `Cfg.part_smul`, `Cfg.mem_slots_smul`: the product of the parts of a pool.
* `TAct.smul`, `Tbl.Agree.smul`, `Tbl.Good.smul`, `FitsAt.smul`, `Fits.smul`, `Step.smul`, `Move.smul`: what a node does
  to the table, fitting, the steps and the moves are equivariant, for a model whose actions are
  equivariant and formulas whose meaning is.
* `Step.supports`: after a step, the names known before and the names that the thread has learnt
  support the pool.  `Move.supports`: after a move, a support of the pool, of the part of the
  environment and of the label supports the pool.  `Move.given_subset`: the names that the pool gives
  are names of the pool.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

/-! ## Finite maps -/

namespace FMap

variable {𝔸 : Type*} {β : Type*} [MulAction (FinPerm 𝔸) β]

instance instMulAction : MulAction (FinPerm 𝔸) (FMap 𝔸 β) where
  one_smul m := ext_val (funext fun a => by
    rw [smul_val, inv_one, FinPerm.one_apply]
    cases m.val a <;> simp only [Option.map_none, Option.map_some, one_smul])
  mul_smul π σ m := ext_val (funext fun a => by
    rw [smul_val, smul_val, smul_val, mul_inv_rev, FinPerm.mul_apply]
    cases m.val (σ⁻¹ (π⁻¹ a)) <;> simp only [Option.map_none, Option.map_some, mul_smul])

/-- The cell of the permuted map at the permuted name. -/
theorem smul_val_apply (π : FinPerm 𝔸) (m : FMap 𝔸 β) (a : 𝔸) :
    (π • m).val (π a) = (m.val a).map fun b => π • b := by
  rw [smul_val, FinPerm.inv_apply_self]

theorem smul_val_of_some (π : FinPerm 𝔸) {m : FMap 𝔸 β} {a : 𝔸} {b : β} (e : m.val a = some b) :
    (π • m).val (π a) = some (π • b) := by
  rw [smul_val_apply, e]
  rfl

theorem smul_val_of_none (π : FinPerm 𝔸) {m : FMap 𝔸 β} {a : 𝔸} (e : m.val a = none) :
    (π • m).val (π a) = none := by
  rw [smul_val_apply, e]
  rfl

theorem mem_smul_dom {π : FinPerm 𝔸} {m : FMap 𝔸 β} {a : 𝔸} :
    π a ∈ (π • m).dom ↔ a ∈ m.dom := by
  rw [smul_dom, FinPerm.mem_map, FinPerm.inv_apply_self]

variable {s : Set 𝔸} {m : FMap 𝔸 β} {a : 𝔸} {b : β}

theorem supports_empty : Supports s (empty : FMap 𝔸 β) := fun π _ => smul_empty π

variable [DecidableEq 𝔸]

theorem supports_insert (hm : Supports s m) (ha : a ∈ s) (hb : Supports s b) :
    Supports s (m.insert a b) := fun π hπ => by
  rw [smul_insert, hm π hπ, hπ a ha, hb π hπ]

theorem supports_erase (hm : Supports s m) (ha : a ∈ s) : Supports s (m.erase a) := fun π hπ => by
  rw [smul_erase, hm π hπ, hπ a ha]

theorem supports_single (ha : a ∈ s) (hb : Supports s b) : Supports s (single a b) := fun π hπ => by
  rw [smul_single, hπ a ha, hb π hπ]

end FMap

/-! ## Options -/

section Opt

variable {𝔸 : Type*} {A : Type*} [Nominal 𝔸 A]

/-- An option of a nominal set, with the action of Mathlib. -/
instance instNominalOption : Nominal 𝔸 (Option A) :=
  { (inferInstance : MulAction (FinPerm 𝔸) (Option A)) with
    exists_supports := fun
      | none => ⟨∅, fun _ _ => rfl⟩
      | some x => (Nominal.exists_supports (𝔸 := 𝔸) x).imp
          fun _ hs π hπ => congrArg some (hs π hπ) }

end Opt

namespace Pool

/-! ## The actions -/

section Act

variable {𝔸 : Type u} {P : Type u}

instance LockE.instSMul [SMul (FinPerm 𝔸) P] : SMul (FinPerm 𝔸) (LockE P) where
  smul π e := match e with
    | .free r => .free (π • r)
    | .held => .held

instance ThrE.instSMul [SMul (FinPerm 𝔸) P] : SMul (FinPerm 𝔸) (ThrE P) where
  smul π e := match e with
    | .running => .running
    | .stopped p => .stopped (π • p)

@[simp] theorem LockE.smul_free [SMul (FinPerm 𝔸) P] (π : FinPerm 𝔸) (r : P) :
    π • LockE.free r = LockE.free (π • r) := rfl

@[simp] theorem LockE.smul_held [SMul (FinPerm 𝔸) P] (π : FinPerm 𝔸) :
    π • (LockE.held : LockE P) = LockE.held := rfl

@[simp] theorem ThrE.smul_running [SMul (FinPerm 𝔸) P] (π : FinPerm 𝔸) :
    π • (ThrE.running : ThrE P) = ThrE.running := rfl

@[simp] theorem ThrE.smul_stopped [SMul (FinPerm 𝔸) P] (π : FinPerm 𝔸) (p : P) :
    π • ThrE.stopped p = ThrE.stopped (π • p) := rfl

@[simp] theorem LockE.smul_isHeld [SMul (FinPerm 𝔸) P] (π : FinPerm 𝔸) (e : LockE P) :
    (π • e).isHeld = e.isHeld := by
  cases e <;> rfl

instance LockE.instMulAction [MulAction (FinPerm 𝔸) P] : MulAction (FinPerm 𝔸) (LockE P) where
  one_smul e := by cases e <;> simp
  mul_smul π ρ e := by cases e <;> simp [mul_smul]

instance ThrE.instMulAction [MulAction (FinPerm 𝔸) P] : MulAction (FinPerm 𝔸) (ThrE P) where
  one_smul e := by cases e <;> simp
  mul_smul π ρ e := by cases e <;> simp [mul_smul]

instance Slot.instSMul : SMul (FinPerm 𝔸) (Slot 𝔸) where
  smul π i := match i with
    | .thr t => .thr (π t)
    | .tok t => .tok (π t)
    | .lock ℓ => .lock (π ℓ)
    | .ent a => .ent (π a)
    | .out t => .out (π t)
    | .rest => .rest
    | .env => .env

@[simp] theorem Slot.smul_thr (π : FinPerm 𝔸) (t : 𝔸) : π • Slot.thr t = Slot.thr (π t) := rfl

@[simp] theorem Slot.smul_tok (π : FinPerm 𝔸) (t : 𝔸) : π • Slot.tok t = Slot.tok (π t) := rfl

@[simp] theorem Slot.smul_lock (π : FinPerm 𝔸) (ℓ : 𝔸) : π • Slot.lock ℓ = Slot.lock (π ℓ) := rfl

@[simp] theorem Slot.smul_ent (π : FinPerm 𝔸) (a : 𝔸) : π • Slot.ent a = Slot.ent (π a) := rfl

@[simp] theorem Slot.smul_out (π : FinPerm 𝔸) (t : 𝔸) : π • Slot.out t = Slot.out (π t) := rfl

@[simp] theorem Slot.smul_rest (π : FinPerm 𝔸) : π • (Slot.rest : Slot 𝔸) = Slot.rest := rfl

@[simp] theorem Slot.smul_env (π : FinPerm 𝔸) : π • (Slot.env : Slot 𝔸) = Slot.env := rfl

instance Slot.instMulAction : MulAction (FinPerm 𝔸) (Slot 𝔸) where
  one_smul i := by cases i <;> rfl
  mul_smul π ρ i := by cases i <;> rfl

end Act

section Tables

variable {𝔸 : Type u} {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]

instance Tbl.instSMul : SMul (FinPerm 𝔸) (Tbl 𝔸 W Fml) where
  smul π T := ⟨π • T.lk, π • T.th⟩

@[simp] theorem Tbl.smul_lk (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) : (π • T).lk = π • T.lk := rfl

@[simp] theorem Tbl.smul_th (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) : (π • T).th = π • T.th := rfl

instance Tbl.instMulAction : MulAction (FinPerm 𝔸) (Tbl 𝔸 W Fml) where
  one_smul T := by
    show (⟨(1 : FinPerm 𝔸) • T.lk, (1 : FinPerm 𝔸) • T.th⟩ : Tbl 𝔸 W Fml) = T
    rw [one_smul, one_smul]
  mul_smul π ρ T := by
    show (⟨(π * ρ) • T.lk, (π * ρ) • T.th⟩ : Tbl 𝔸 W Fml) = ⟨π • ρ • T.lk, π • ρ • T.th⟩
    rw [mul_smul, mul_smul]

instance Lbl.instSMul : SMul (FinPerm 𝔸) (Lbl 𝔸 W Fml) where
  smul π l := match l with
    | .fork a Q => .fork (π a) (π • Q)
    | .stop a p => .stop (π a) (π • p)
    | .join a p => .join (π a) (π • p)
    | .detach a => .detach (π a)
    | .newlock ℓ R r => .newlock (π ℓ) (π • R) (π • r)
    | .acquire ℓ r => .acquire (π ℓ) (π • r)
    | .release ℓ r => .release (π ℓ) (π • r)
    | .destroy ℓ r => .destroy (π ℓ) (π • r)

@[simp] theorem Lbl.smul_fork (π : FinPerm 𝔸) (a : 𝔸) (Q : Fml) :
    π • (Lbl.fork a Q : Lbl 𝔸 W Fml) = Lbl.fork (π a) (π • Q) := rfl

@[simp] theorem Lbl.smul_stop (π : FinPerm 𝔸) (a : 𝔸) (p : Part 𝔸 W Fml) :
    π • (Lbl.stop a p : Lbl 𝔸 W Fml) = Lbl.stop (π a) (π • p) := rfl

@[simp] theorem Lbl.smul_join (π : FinPerm 𝔸) (a : 𝔸) (p : Part 𝔸 W Fml) :
    π • (Lbl.join a p : Lbl 𝔸 W Fml) = Lbl.join (π a) (π • p) := rfl

@[simp] theorem Lbl.smul_detach (π : FinPerm 𝔸) (a : 𝔸) :
    π • (Lbl.detach a : Lbl 𝔸 W Fml) = Lbl.detach (π a) := rfl

@[simp] theorem Lbl.smul_newlock (π : FinPerm 𝔸) (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml) :
    π • (Lbl.newlock ℓ R r : Lbl 𝔸 W Fml) = Lbl.newlock (π ℓ) (π • R) (π • r) := rfl

@[simp] theorem Lbl.smul_acquire (π : FinPerm 𝔸) (ℓ : 𝔸) (r : Part 𝔸 W Fml) :
    π • (Lbl.acquire ℓ r : Lbl 𝔸 W Fml) = Lbl.acquire (π ℓ) (π • r) := rfl

@[simp] theorem Lbl.smul_release (π : FinPerm 𝔸) (ℓ : 𝔸) (r : Part 𝔸 W Fml) :
    π • (Lbl.release ℓ r : Lbl 𝔸 W Fml) = Lbl.release (π ℓ) (π • r) := rfl

@[simp] theorem Lbl.smul_destroy (π : FinPerm 𝔸) (ℓ : 𝔸) (r : Part 𝔸 W Fml) :
    π • (Lbl.destroy ℓ r : Lbl 𝔸 W Fml) = Lbl.destroy (π ℓ) (π • r) := rfl

instance Lbl.instMulAction : MulAction (FinPerm 𝔸) (Lbl 𝔸 W Fml) where
  one_smul l := by cases l <;> simp
  mul_smul π ρ l := by cases l <;> simp [mul_smul]

variable {X : Type u}

instance MvLbl.instSMul [SMul (FinPerm 𝔸) X] : SMul (FinPerm 𝔸) (MvLbl 𝔸 W Fml X) where
  smul π l := match l with
    | .quiet => .quiet
    | .node l => .node (π • l)
    | .cont t x p o => .cont (π t) (π • x) (π • p) (π • o)

@[simp] theorem MvLbl.smul_quiet [SMul (FinPerm 𝔸) X] (π : FinPerm 𝔸) :
    π • (MvLbl.quiet : MvLbl 𝔸 W Fml X) = MvLbl.quiet := rfl

@[simp] theorem MvLbl.smul_node [SMul (FinPerm 𝔸) X] (π : FinPerm 𝔸) (l : Lbl 𝔸 W Fml) :
    π • (MvLbl.node l : MvLbl 𝔸 W Fml X) = MvLbl.node (π • l) := rfl

@[simp] theorem MvLbl.smul_cont [SMul (FinPerm 𝔸) X] (π : FinPerm 𝔸) (t : 𝔸) (x : X)
    (p : Part 𝔸 W Fml) (o : Option Fml) :
    π • (MvLbl.cont t x p o : MvLbl 𝔸 W Fml X) = MvLbl.cont (π t) (π • x) (π • p) (π • o) := rfl

instance MvLbl.instMulAction [MulAction (FinPerm 𝔸) X] :
    MulAction (FinPerm 𝔸) (MvLbl 𝔸 W Fml X) where
  one_smul l := by cases l <;> simp
  mul_smul π ρ l := by cases l <;> simp [mul_smul]

variable [DecidableEq 𝔸]

variable [Infinite 𝔸]

/-- The names that the pool gives at a node of the environment: the part that a `join`, an `acquire` or
a `destroy` takes from the table. -/
noncomputable def Lbl.given : Lbl 𝔸 W Fml → Finset 𝔸
  | .join _ p => supp p
  | .acquire _ r => supp r
  | .destroy _ r => supp r
  | _ => ∅

/-- The names of the node itself: its id or its lock, and its formula. -/
noncomputable def Lbl.head : Lbl 𝔸 W Fml → Finset 𝔸
  | .fork a Q => {a} ∪ supp Q
  | .stop a _ => {a}
  | .join a _ => {a}
  | .detach a => {a}
  | .newlock ℓ R _ => {ℓ} ∪ supp R
  | .acquire ℓ _ => {ℓ}
  | .release ℓ _ => {ℓ}
  | .destroy ℓ _ => {ℓ}

/-- The names of a label. -/
noncomputable def Lbl.names : Lbl 𝔸 W Fml → Finset 𝔸
  | .fork a Q => {a} ∪ supp Q
  | .stop a p => {a} ∪ supp p
  | .join a p => {a} ∪ supp p
  | .detach a => {a}
  | .newlock ℓ R r => {ℓ} ∪ (supp R ∪ supp r)
  | .acquire ℓ r => {ℓ} ∪ supp r
  | .release ℓ r => {ℓ} ∪ supp r
  | .destroy ℓ r => {ℓ} ∪ supp r

/-- The names that the pool gives in a move: the id, the result, the part and the run token of
a result that leaves the outbox, and what it gives at a node. -/
noncomputable def MvLbl.given [Nominal 𝔸 X] : MvLbl 𝔸 W Fml X → Finset 𝔸
  | .cont t x p o => {t} ∪ (supp x ∪ (supp p ∪ supp o))
  | .node l => l.given
  | _ => ∅

/-- The names of the label of a move. -/
noncomputable def MvLbl.names [Nominal 𝔸 X] : MvLbl 𝔸 W Fml X → Finset 𝔸
  | .quiet => ∅
  | .node l => l.names
  | .cont t x p o => {t} ∪ (supp x ∪ (supp p ∪ supp o))

end Tables

/-! ## The action on a pool -/

section Cfg

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

instance Cfg.instSMul : SMul (FinPerm 𝔸) (Cfg 𝔸 S W Fml X) where
  smul π σ := ⟨π • σ.toTbl, π • σ.pool, π • σ.tok, π • σ.out, π • σ.rest⟩

instance Cfg.instMulAction : MulAction (FinPerm 𝔸) (Cfg 𝔸 S W Fml X) where
  one_smul σ := by
    show (⟨(1 : FinPerm 𝔸) • σ.toTbl, (1 : FinPerm 𝔸) • σ.pool, (1 : FinPerm 𝔸) • σ.tok,
      (1 : FinPerm 𝔸) • σ.out, (1 : FinPerm 𝔸) • σ.rest⟩ : Cfg 𝔸 S W Fml X) = σ
    rw [one_smul, one_smul, one_smul, one_smul, one_smul]
  mul_smul π ρ σ := by
    change Cfg.mk _ _ _ _ _ = Cfg.mk _ _ _ _ _
    simp only [mul_smul]
    rfl

end Cfg

end Pool

end SSA

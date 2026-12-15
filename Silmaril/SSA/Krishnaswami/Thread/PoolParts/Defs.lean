module

public import Silmaril.SSA.Krishnaswami.Thread.Parts.Thms
public import Silmaril.SSA.Krishnaswami.Thread.World.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolParts.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A pool with its parts (lab-assertions-monad.md 4.3, 4.4)

A pool of threads is run with its parts, beside a part of the environment.

* `LockE`, `ThrE`: the state of a lock in the table, `free r` or `held`, and of a thread, `running` or
  `stopped p`.  `Tbl`: the table.  A lock has its formula and its state, and so has a thread.
* `Cfg`: a table, a pool, the run tokens of its threads, an outbox and the rest.  The pool is a
  finite map from ids to a thread tree with formulas and a part.  The part of a thread `t` is that
  part with the run token `run(t, Q)`, if `tok` has `t ↦ Q`: the token is kept beside the part, and safety
  of the tree is stated at the part without it.  The outbox is a finite map from ids to a result
  and a part.
* `Slot`: the places where a part is: a thread, the run token of a thread, a lock of the table, a
  thread of the table, a place of the outbox, the rest, the environment.  `Cfg.part σ g`: the part at each slot, with `g` for the
  environment.  `Cfg.slots σ`: the slots of `σ`.  The whole is their product.
* `Lbl`: what a node does to the table: `fork a Q`, `stop a p`, `join a p`, `detach a`, `newlock ℓ R r`,
  `acquire ℓ r`, `release ℓ r`, `destroy ℓ r`.  These are the moves of a node of 4.4.
* `TAct sem T p l T' p'`: the node `l`, done with the part `p`, takes the table `T` to `T'` and the part to
  `p'`.  It is a line of 4.3, without the run token: that of a thread of the pool is beside its part.
* `EAct sem T g l T' g'`: the node `l`, done by the environment with its part `g`.  It is `TAct` with the run
  token: after a `fork` the environment has the handle and the run token; a `stop` takes the run
  token, and with no entry of the thread in the table it takes nothing else.
* `Tbl.Agree T z`: the tokens of the whole `z` agree with the table.  `Tbl.Good sem T`: the table is
  good.  `FitsAt sem σ g z`, `Fits sem σ g`: the pool fits the part `g` of the environment.
* `Step M sem σ g t B N σ'`: a step of the thread `t` of the pool.  `B` is the names that it makes, and `N` the
  names that the thread learns.  `Fault M sem σ g`: a thread of the pool faults.
* `MvLbl`, `Move sem σ g l σ' g'`: a move of the environment.
* `Run M sem D σ g e D' σ' g'`: a run along the finite trace `e`.  `D` is the names that the pool
  knows.  The names that a step makes avoid them.

`E`, `D̄` and `Ā` of 4.4 are not here.

The pool with its parts is in the namespace `SSA.Pool`: other parts of the library have a `Step`, a
`Run`, a `Good`, a `Fits` and an `Lbl` of their own.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

/-! ## The table and the pool -/

/-- The state of a lock in the table: free, with the part that it keeps, or held. -/
inductive LockE (P : Type u) : Type u
  | free (r : P)
  | held

/-- The state of a thread in the table: running, or stopped with the part that it left. -/
inductive ThrE (P : Type u) : Type u
  | running
  | stopped (p : P)

/-- The part that a lock keeps. -/
def LockE.part {P : Type u} [SepAlg P] : LockE P → P
  | .free r => r
  | .held => emp

/-- The lock is held. -/
def LockE.isHeld {P : Type u} : LockE P → Bool
  | .free _ => false
  | .held => true

/-- The part that a thread left. -/
def ThrE.part {P : Type u} [SepAlg P] : ThrE P → P
  | .running => emp
  | .stopped p => p

/-- The table: a lock has its formula and its state, and a thread the formula of its handle and
its state. -/
structure Tbl (𝔸 W Fml : Type u) : Type u where
  /-- the locks -/
  lk : FMap 𝔸 (Fml × LockE (Part 𝔸 W Fml))
  /-- the threads -/
  th : FMap 𝔸 (Fml × ThrE (Part 𝔸 W Fml))

/-- A pool with its parts: a table, the threads, the outbox and the rest. -/
structure Cfg (𝔸 : Type u) (S : ActSig.{u}) (W Fml X : Type u) extends Tbl 𝔸 W Fml where
  /-- the threads: a tree and a part -/
  pool : FMap 𝔸 (Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml)
  /-- the run tokens of the threads: `t ↦ Q` if the thread `t` of the pool has the token `run(t, Q)` -/
  tok : FMap 𝔸 Fml
  /-- the outbox: the thread `t` has returned `x` with the part `p` -/
  out : FMap 𝔸 (X × Part 𝔸 W Fml)
  /-- the parts left by the threads that stopped with no entry in the table -/
  rest : Part 𝔸 W Fml

/-- The places where a part is. -/
inductive Slot (𝔸 : Type u) : Type u
  | thr (t : 𝔸)
  | tok (t : 𝔸)
  | lock (ℓ : 𝔸)
  | ent (a : 𝔸)
  | out (t : 𝔸)
  | rest
  | env
  deriving DecidableEq

/-- What a node does to the table.  These are the moves of a node of the environment. -/
inductive Lbl (𝔸 W Fml : Type u) : Type u
  | fork (a : 𝔸) (Q : Fml)
  | stop (a : 𝔸) (p : Part 𝔸 W Fml)
  | join (a : 𝔸) (p : Part 𝔸 W Fml)
  | detach (a : 𝔸)
  | newlock (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml)
  | acquire (ℓ : 𝔸) (r : Part 𝔸 W Fml)
  | release (ℓ : 𝔸) (r : Part 𝔸 W Fml)
  | destroy (ℓ : 𝔸) (r : Part 𝔸 W Fml)

section Defs

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W Fml X : Type u}

namespace Tbl

/-- The table with the thread `a` at `e`. -/
def thIns (T : Tbl 𝔸 W Fml) (a : 𝔸) (e : Fml × ThrE (Part 𝔸 W Fml)) : Tbl 𝔸 W Fml :=
  ⟨T.lk, T.th.insert a e⟩

/-- The table without the thread `a`. -/
def thDel (T : Tbl 𝔸 W Fml) (a : 𝔸) : Tbl 𝔸 W Fml := ⟨T.lk, T.th.erase a⟩

/-- The table with the lock `ℓ` at `e`. -/
def lkIns (T : Tbl 𝔸 W Fml) (ℓ : 𝔸) (e : Fml × LockE (Part 𝔸 W Fml)) : Tbl 𝔸 W Fml :=
  ⟨T.lk.insert ℓ e, T.th⟩

/-- The table without the lock `ℓ`. -/
def lkDel (T : Tbl 𝔸 W Fml) (ℓ : 𝔸) : Tbl 𝔸 W Fml := ⟨T.lk.erase ℓ, T.th⟩

end Tbl

namespace Lbl

/-- The id of the thread that the node makes. -/
def new : Lbl 𝔸 W Fml → Finset 𝔸
  | .fork a _ => {a}
  | _ => ∅

/-- The name that the node makes: the id of a thread, or a lock. -/
def made : Lbl 𝔸 W Fml → Finset 𝔸
  | .fork a _ => {a}
  | .newlock ℓ _ _ => {ℓ}
  | _ => ∅

end Lbl

namespace Cfg

/-- The pool with another table. -/
def withTbl (σ : Cfg 𝔸 S W Fml X) (T : Tbl 𝔸 W Fml) : Cfg 𝔸 S W Fml X := { σ with toTbl := T }

/-- The pool with the thread `t` at the tree `c` with the part `p`. -/
def setThr (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    Cfg 𝔸 S W Fml X :=
  { σ with pool := σ.pool.insert t (c, p) }

/-- The pool without the thread `t`. -/
def dropThr (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) : Cfg 𝔸 S W Fml X := { σ with pool := σ.pool.erase t }

/-- The pool with the run token `run(a, Q)` for its thread `a`. -/
def setTok (σ : Cfg 𝔸 S W Fml X) (a : 𝔸) (Q : Fml) : Cfg 𝔸 S W Fml X :=
  { σ with tok := σ.tok.insert a Q }

/-- The pool without the run token of `a`. -/
def dropTok (σ : Cfg 𝔸 S W Fml X) (a : 𝔸) : Cfg 𝔸 S W Fml X := { σ with tok := σ.tok.erase a }

/-- The pool with the run token `o` for `a`, or with none. -/
def putTok (σ : Cfg 𝔸 S W Fml X) (a : 𝔸) (o : Option Fml) : Cfg 𝔸 S W Fml X :=
  { σ with tok := match o with
      | none => σ.tok.erase a
      | some Q => σ.tok.insert a Q }

/-- The pool with the result `x` of `t`, and the part `p`, in the outbox. -/
def putOut (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) (x : X) (p : Part 𝔸 W Fml) : Cfg 𝔸 S W Fml X :=
  { σ with out := σ.out.insert t (x, p) }

/-- The pool without the result of `t` in the outbox. -/
def dropOut (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) : Cfg 𝔸 S W Fml X := { σ with out := σ.out.erase t }

/-- The pool with another rest. -/
def setRest (σ : Cfg 𝔸 S W Fml X) (r : Part 𝔸 W Fml) : Cfg 𝔸 S W Fml X := { σ with rest := r }

/-- The slots of a pool. -/
def slots (σ : Cfg 𝔸 S W Fml X) : Finset (Slot 𝔸) :=
  insert .rest (insert .env (σ.pool.dom.image .thr ∪ σ.tok.dom.image .tok ∪
    σ.lk.dom.image .lock ∪ σ.th.dom.image .ent ∪ σ.out.dom.image .out))

end Cfg

end Defs

/-! ## The parts of a pool -/

section Parts

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

namespace Lbl

/-- The names that a thread learns at the node. -/
noncomputable def learnt : Lbl 𝔸 W Fml → Finset 𝔸
  | .fork a _ => {a}
  | .join _ p => supp p
  | .newlock ℓ _ _ => {ℓ}
  | .acquire _ r => supp r
  | .destroy _ r => supp r
  | _ => ∅

end Lbl

variable (W) in
/-- The run token `run(t, Q)` as a part, or the unit for no token. -/
def optTok (t : 𝔸) (o : Option Fml) : Part 𝔸 W Fml := (o.map (runTok W t)).getD emp

namespace Cfg

/-- The run token of the thread `t`, as a part: the unit, if it has none. -/
def tokPart (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) : Part 𝔸 W Fml := optTok W t (σ.tok.val t)

/-- The part at each slot.  The environment has `g`. -/
def part (σ : Cfg 𝔸 S W Fml X) (g : Part 𝔸 W Fml) : Slot 𝔸 → Part 𝔸 W Fml
  | .thr t => ((σ.pool.val t).map Prod.snd).getD emp
  | .tok t => σ.tokPart t
  | .lock ℓ => ((σ.lk.val ℓ).map fun e => e.2.part).getD emp
  | .ent a => ((σ.th.val a).map fun e => e.2.part).getD emp
  | .out t => ((σ.out.val t).map Prod.snd).getD emp
  | .rest => σ.rest
  | .env => g

end Cfg

/-! ## What a node does to the table -/

/-- The node `l`, done with the part `p`, takes the table `T` to `T'` and the part to `p'`.  Each
constructor is a line of 4.3, without the run token: a thread of the pool has its run token
beside its part, and a `fork` or a `stop` of the environment is in `EAct`. -/
inductive TAct (sem : Fml → Set (Part 𝔸 W Fml)) :
    Tbl 𝔸 W Fml → Part 𝔸 W Fml → Lbl 𝔸 W Fml → Tbl 𝔸 W Fml → Part 𝔸 W Fml → Prop
  /-- a new id; the part gets the handle -/
  | fork {T : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} (a : 𝔸) (Q : Fml) :
      T.th.val a = none → Join p (hdl W a Q) p' →
      TAct sem T p (.fork a Q) (T.thIns a (Q, .running)) p'
  /-- the thread `a` is running; it leaves a part of the formula of its handle -/
  | stop {T : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} (a : 𝔸) (Q : Fml) (pq : Part 𝔸 W Fml) :
      T.th.val a = some (Q, .running) → pq ∈ sem Q → Join pq p' p →
      TAct sem T p (.stop a pq) (T.thIns a (Q, .stopped pq)) p'
  /-- the part has the handle, and `a` has stopped: the entry and the handle go, and the part gets
  what `a` left -/
  | join {T : Tbl 𝔸 W Fml} {p p₀ p' : Part 𝔸 W Fml} (a : 𝔸) (Q : Fml) (pq : Part 𝔸 W Fml) :
      Join p₀ (hdl W a Q) p → T.th.val a = some (Q, .stopped pq) → Join p₀ pq p' →
      TAct sem T p (.join a pq) (T.thDel a) p'
  /-- the part has the handle, and the formula has only the empty part: the handle and the entry
  go -/
  | detach {T : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} (a : 𝔸) (Q : Fml)
      (e : ThrE (Part 𝔸 W Fml)) :
      Join p' (hdl W a Q) p → (∀ pq ∈ sem Q, pq = emp) → T.th.val a = some (Q, e) →
      e.part = emp → TAct sem T p (.detach a) (T.thDel a) p'
  /-- a new lock, free with a part of its formula; the part gets the whole cell -/
  | newlock {T : Tbl 𝔸 W Fml} {p p₀ p' : Part 𝔸 W Fml} (ℓ : 𝔸) (R : Fml) (pR : Part 𝔸 W Fml) :
      Precise sem R → T.lk.val ℓ = none → pR ∈ sem R → Join pR p₀ p →
      Join p₀ (cell W ℓ (LCell.full false R)) p' →
      TAct sem T p (.newlock ℓ R pR) (T.lkIns ℓ (R, .free pR)) p'
  /-- the part has a cell that is not held, and the lock is free: it is held, the cell is held,
  and the part gets what the lock kept -/
  | acquire {T : Tbl 𝔸 W Fml} {p p₀ p₁ p' : Part 𝔸 W Fml} (ℓ : 𝔸) (cl : LCell Fml)
      (r : Part 𝔸 W Fml) :
      cl.held = false → Join p₀ (cell W ℓ cl) p → T.lk.val ℓ = some (cl.fml, .free r) →
      Join p₀ (cell W ℓ (cl.setHeld true)) p₁ → Join p₁ r p' →
      TAct sem T p (.acquire ℓ r) (T.lkIns ℓ (cl.fml, .held)) p'
  /-- the part has a held cell and a part of the formula: the lock is free with it, and the cell
  is not held -/
  | release {T : Tbl 𝔸 W Fml} {p p₀ p₁ p' : Part 𝔸 W Fml} (ℓ : 𝔸) (cl : LCell Fml)
      (pR : Part 𝔸 W Fml) :
      cl.held = true → Join p₀ (cell W ℓ cl) p → T.lk.val ℓ = some (cl.fml, .held) →
      pR ∈ sem cl.fml → Join pR p₁ p₀ → Join p₁ (cell W ℓ (cl.setHeld false)) p' →
      TAct sem T p (.release ℓ pR) (T.lkIns ℓ (cl.fml, .free pR)) p'
  /-- the part has the whole cell, not held, and the lock is free: the entry and the cell go, and
  the part gets what the lock kept -/
  | destroy {T : Tbl 𝔸 W Fml} {p p₀ p' : Part 𝔸 W Fml} (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml) :
      Join p₀ (cell W ℓ (LCell.full false R)) p → T.lk.val ℓ = some (R, .free r) →
      Join p₀ r p' → TAct sem T p (.destroy ℓ r) (T.lkDel ℓ) p'

/-- The node is not a `fork` or a `stop`: it makes no run token and takes none. -/
def Lbl.plain : Lbl 𝔸 W Fml → Prop
  | .fork _ _ => False
  | .stop _ _ => False
  | _ => True

/-- The node `l`, done by the environment with its part `g`, takes the table `T` to `T'` and the part
to `g'`.  It is `TAct`, with the run token in the part. -/
inductive EAct (sem : Fml → Set (Part 𝔸 W Fml)) :
    Tbl 𝔸 W Fml → Part 𝔸 W Fml → Lbl 𝔸 W Fml → Tbl 𝔸 W Fml → Part 𝔸 W Fml → Prop
  /-- a new id; the part gets the handle and the run token -/
  | fork {T T' : Tbl 𝔸 W Fml} {g g₁ g' : Part 𝔸 W Fml} (a : 𝔸) (Q : Fml) :
      TAct sem T g (.fork a Q) T' g₁ → Join g₁ (runTok W a Q) g' →
      EAct sem T g (.fork a Q) T' g'
  /-- the part has the run token of `a`, and the table has `a` running: the token goes, and `a`
  leaves a part of the formula -/
  | stop {T T' : Tbl 𝔸 W Fml} {g g₁ g' : Part 𝔸 W Fml} (a : 𝔸) (Q : Fml) (pq : Part 𝔸 W Fml) :
      Join g₁ (runTok W a Q) g → T.th.val a = some (Q, .running) →
      TAct sem T g₁ (.stop a pq) T' g' → EAct sem T g (.stop a pq) T' g'
  /-- the part has the run token of `a`, and the table has no entry of `a`: the token goes -/
  | gone {T : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} (a : 𝔸) (Q : Fml) (pq : Part 𝔸 W Fml) :
      Join g' (runTok W a Q) g → T.th.val a = none → pq ∈ sem Q →
      EAct sem T g (.stop a pq) T g'
  /-- another node -/
  | node {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml} :
      l.plain → TAct sem T g l T' g' → EAct sem T g l T' g'

/-! ## A pool that fits a part of the environment -/

/-- The tokens of the whole agree with the table: a handle `a ↦ Q` exactly for the threads of the
table, and the whole cell of `ℓ` exactly for its locks, held exactly if the lock is; the run
token `a ↦ Q` for a thread that the table has running with `Q`, and none for a thread that it has
stopped.  A thread with no entry may have a run token: it was detached and has not stopped. -/
structure Tbl.Agree (T : Tbl 𝔸 W Fml) (z : Part 𝔸 W Fml) : Prop where
  /-- the handles -/
  hdls : ∀ a, z.2.1.val a = (T.th.val a).map fun e => (⟨e.1⟩ : Excl Fml)
  /-- the cells -/
  cells : ∀ ℓ, z.2.2.1.val ℓ = (T.lk.val ℓ).map fun e => LCell.full e.2.isHeld e.1
  /-- the run token of a thread that is running -/
  runs : ∀ a Q, T.th.val a = some (Q, .running) → z.2.2.2.val a = some ⟨Q⟩
  /-- no run token of a thread that has stopped -/
  stopped : ∀ a Q p, T.th.val a = some (Q, .stopped p) → z.2.2.2.val a = none

/-- The table is good: what a free lock keeps is in its formula, what a thread left is in the
formula of its handle, and the formula of a lock is precise. -/
structure Tbl.Good (sem : Fml → Set (Part 𝔸 W Fml)) (T : Tbl 𝔸 W Fml) : Prop where
  /-- a free lock -/
  free : ∀ ℓ R r, T.lk.val ℓ = some (R, .free r) → r ∈ sem R
  /-- a thread that has stopped -/
  stopped : ∀ a Q p, T.th.val a = some (Q, .stopped p) → p ∈ sem Q
  /-- the formula of a lock -/
  precise : ∀ ℓ e, T.lk.val ℓ = some e → Precise sem e.1

/-- The pool `σ` fits the part `g` of the environment, with the whole `z`. -/
structure FitsAt (sem : Fml → Set (Part 𝔸 W Fml)) (σ : Cfg 𝔸 S W Fml X) (g z : Part 𝔸 W Fml) :
    Prop where
  /-- the product of the parts is defined: it is `z` -/
  prod : BigJoin (σ.part g) σ.slots z
  /-- the tokens agree with the table -/
  agree : σ.toTbl.Agree z
  /-- the table is good -/
  good : σ.toTbl.Good sem
  /-- a thread of the pool has no result in the outbox -/
  out : Disjoint σ.pool.dom σ.out.dom

/-- The pool `σ` fits the part `g` of the environment. -/
def Fits (sem : Fml → Set (Part 𝔸 W Fml)) (σ : Cfg 𝔸 S W Fml X) (g : Part 𝔸 W Fml) : Prop :=
  ∃ z, FitsAt sem σ g z

/-! ## Steps, faults, moves and runs -/

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- A step of the thread `t` of the pool, beside the part `g` of the environment.  `B` is the names
that the step makes, and `N` the names that the thread learns. -/
inductive Step (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) :
    Cfg 𝔸 S W Fml X → Part 𝔸 W Fml → 𝔸 → Finset 𝔸 → Finset 𝔸 → Cfg 𝔸 S W Fml X → Prop
  /-- an action of the model: a step from the part of the thread and the product `e` of all the
  rest -/
  | base {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {k : S.Kind} {v : S.Arg k}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p e z : Part 𝔸 W Fml}
      {B : Finset 𝔸} {b : S.Ret k} {w' h' : W} :
      σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p) →
      BigJoin (σ.part g) (σ.slots.erase (.thr t)) e → Join p e z →
      M.ActStep ⟨k, v⟩ z.1 B b w' → Join h' e.1 w' →
      Step M sem σ g t B (supp z.1 ∪ supp (b, w')) (σ.setThr t (κ b) (h', p.2))
  /-- `fork[P, Q]`: the sub-part in `P` goes to the child, which has a new id and the run token;
  the parent gets the handle.  The new id is not the id of a thread that is running: no part
  of the whole has a run token of it -/
  | fork {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {P Q : Fml}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {p pc pp pp' z : Part 𝔸 W Fml} {a : 𝔸} {T' : Tbl 𝔸 W Fml} :
      σ.pool.val t = some (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p) → Precise sem P → pc ∈ sem P →
      Join pc pp p → a ∉ σ.pool.dom → a ∉ σ.out.dom → TAct sem σ.toTbl pp (.fork a Q) T' pp' →
      BigJoin (σ.part g) σ.slots z → a ∉ z.2.2.2.dom →
      Step M sem σ g t {a} {a}
        ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl T').setThr t
          (κ (Sum.inl a)) pp').setTok a Q)
  /-- `stop`, for a thread with the run token `run(t, Q)` that the table has running: the token
  goes, and the thread leaves its part, which is in the formula -/
  | stop {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {p : Part 𝔸 W Fml} {Q : Fml} :
      σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p) → σ.tok.val t = some Q →
      σ.th.val t = some (Q, .running) → p ∈ sem Q →
      Step M sem σ g t ∅ ∅
        (((σ.withTbl (σ.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t)
  /-- `stop`, for a thread with the run token `run(t, Q)` and no entry: the token goes, and its
  part, which is in the formula, goes to the rest -/
  | stopRest {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {p r' : Part 𝔸 W Fml} {Q : Fml} :
      σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p) → σ.tok.val t = some Q →
      p ∈ sem Q → σ.th.val t = none → Join p σ.rest r' →
      Step M sem σ g t ∅ ∅ (((σ.dropThr t).setRest r').dropTok t)
  /-- `ret x`: the result and the part go to the outbox; the run token of the thread, if it has
  one, stays with the result -/
  | ret {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {x : X} {p : Part 𝔸 W Fml} :
      σ.pool.val t = some (Tree.ret x, p) → Step M sem σ g t ∅ ∅ ((σ.dropThr t).putOut t x p)
  /-- `join a` -/
  | join {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t a : 𝔸}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {p pq p' : Part 𝔸 W Fml} {T' : Tbl 𝔸 W Fml} :
      σ.pool.val t = some (Tree.node ⟨.inr .join, a⟩ κ, p) →
      TAct sem σ.toTbl p (.join a pq) T' p' →
      Step M sem σ g t ∅ (supp pq) ((σ.withTbl T').setThr t (κ PUnit.unit) p')
  /-- `detach a` -/
  | detach {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t a : 𝔸}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {p p' : Part 𝔸 W Fml} {T' : Tbl 𝔸 W Fml} :
      σ.pool.val t = some (Tree.node ⟨.inr .detach, a⟩ κ, p) →
      TAct sem σ.toTbl p (.detach a) T' p' →
      Step M sem σ g t ∅ ∅ ((σ.withTbl T').setThr t (κ PUnit.unit) p')
  /-- `newlock[R]` -/
  | newlock {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {R : Fml}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, R⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {p r p' : Part 𝔸 W Fml} {ℓ : 𝔸} {T' : Tbl 𝔸 W Fml} :
      σ.pool.val t = some (Tree.node ⟨.inr .newlock, R⟩ κ, p) →
      TAct sem σ.toTbl p (.newlock ℓ R r) T' p' →
      Step M sem σ g t {ℓ} {ℓ} ((σ.withTbl T').setThr t (κ ℓ) p')
  /-- `acquire ℓ` -/
  | acquire {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t ℓ : 𝔸}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {p r p' : Part 𝔸 W Fml} {T' : Tbl 𝔸 W Fml} :
      σ.pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ, p) →
      TAct sem σ.toTbl p (.acquire ℓ r) T' p' →
      Step M sem σ g t ∅ (supp r) ((σ.withTbl T').setThr t (κ PUnit.unit) p')
  /-- `release ℓ` -/
  | release {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t ℓ : 𝔸}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {p r p' : Part 𝔸 W Fml} {T' : Tbl 𝔸 W Fml} :
      σ.pool.val t = some (Tree.node ⟨.inr .release, ℓ⟩ κ, p) →
      TAct sem σ.toTbl p (.release ℓ r) T' p' →
      Step M sem σ g t ∅ ∅ ((σ.withTbl T').setThr t (κ PUnit.unit) p')
  /-- `destroy ℓ` -/
  | destroy {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t ℓ : 𝔸}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {p r p' : Part 𝔸 W Fml} {T' : Tbl 𝔸 W Fml} :
      σ.pool.val t = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ, p) →
      TAct sem σ.toTbl p (.destroy ℓ r) T' p' →
      Step M sem σ g t ∅ (supp r) ((σ.withTbl T').setThr t (κ PUnit.unit) p')

/-- A thread of the pool faults: its action faults, or what its line asks of its part is not
so. -/
inductive Fault (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) :
    Cfg 𝔸 S W Fml X → Part 𝔸 W Fml → Prop
  /-- an action of the model faults from the whole -/
  | base {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {k : S.Kind} {v : S.Arg k}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p z : Part 𝔸 W Fml} :
      σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p) → BigJoin (σ.part g) σ.slots z →
      M.step ⟨k, v⟩ z.1 = none → Fault M sem σ g
  /-- `fork[P, Q]`: `P` is not precise, or the part has no sub-part in it -/
  | fork {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {P Q : Fml}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {p : Part 𝔸 W Fml} :
      σ.pool.val t = some (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p) →
      ¬ (Precise sem P ∧ ∃ pc pp : Part 𝔸 W Fml, pc ∈ sem P ∧ Join pc pp p) → Fault M sem σ g
  /-- `stop`: the thread has no run token, or its part is not in the formula of the token -/
  | stop {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {p : Part 𝔸 W Fml} :
      σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p) →
      (∀ Q, σ.tok.val t = some Q → p ∉ sem Q) → Fault M sem σ g
  /-- `join a`: the part has no handle of `a` -/
  | join {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t a : 𝔸}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {p : Part 𝔸 W Fml} :
      σ.pool.val t = some (Tree.node ⟨.inr .join, a⟩ κ, p) →
      ¬ (∃ (Q : Fml) (p₀ : Part 𝔸 W Fml), Join p₀ (hdl W a Q) p) → Fault M sem σ g
  /-- `detach a`: the part has no handle of `a` whose formula has only the empty part -/
  | detach {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t a : 𝔸}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {p : Part 𝔸 W Fml} :
      σ.pool.val t = some (Tree.node ⟨.inr .detach, a⟩ κ, p) →
      ¬ (∃ (Q : Fml) (p₀ : Part 𝔸 W Fml), Join p₀ (hdl W a Q) p ∧ ∀ pq ∈ sem Q, pq = emp) →
      Fault M sem σ g
  /-- `newlock[R]`: `R` is not precise, or the part has no sub-part in it -/
  | newlock {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {R : Fml}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, R⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {p : Part 𝔸 W Fml} :
      σ.pool.val t = some (Tree.node ⟨.inr .newlock, R⟩ κ, p) →
      ¬ (Precise sem R ∧ ∃ pR p₀ : Part 𝔸 W Fml, pR ∈ sem R ∧ Join pR p₀ p) → Fault M sem σ g
  /-- `acquire ℓ`: the part has no cell of `ℓ` that is not held -/
  | acquire {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t ℓ : 𝔸}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {p : Part 𝔸 W Fml} :
      σ.pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ, p) →
      ¬ (∃ (cl : LCell Fml) (p₀ : Part 𝔸 W Fml), cl.held = false ∧ Join p₀ (cell W ℓ cl) p) →
      Fault M sem σ g
  /-- `release ℓ`: the part has no held cell of `ℓ` with a part of the formula beside it -/
  | release {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t ℓ : 𝔸}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {p : Part 𝔸 W Fml} :
      σ.pool.val t = some (Tree.node ⟨.inr .release, ℓ⟩ κ, p) →
      ¬ (∃ (cl : LCell Fml) (p₀ pR p₁ : Part 𝔸 W Fml), cl.held = true ∧
        Join p₀ (cell W ℓ cl) p ∧ pR ∈ sem cl.fml ∧ Join pR p₁ p₀) → Fault M sem σ g
  /-- `destroy ℓ`: the part has not the whole cell of `ℓ`, not held -/
  | destroy {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t ℓ : 𝔸}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {p : Part 𝔸 W Fml} :
      σ.pool.val t = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ, p) →
      ¬ (∃ (R : Fml) (p₀ : Part 𝔸 W Fml), Join p₀ (cell W ℓ (LCell.full false R)) p) →
      Fault M sem σ g

/-- The moves of the environment. -/
inductive MvLbl (𝔸 W Fml X : Type u) : Type u
  /-- the environment changes its part, with the same tokens -/
  | quiet
  /-- what a node does, with the part of the environment -/
  | node (l : Lbl 𝔸 W Fml)
  /-- a result leaves the outbox, and the environment gets its part, with the run token of the
  thread if it has one -/
  | cont (t : 𝔸) (x : X) (p : Part 𝔸 W Fml) (o : Option Fml)

/-- The name that a move of the environment makes: the id of a thread that a node forks, or the
lock that a node makes. -/
def MvLbl.made : MvLbl 𝔸 W Fml X → Finset 𝔸
  | .node l => l.made
  | _ => ∅

/-- A move of the environment, from the part `g` to the part `g'`. -/
inductive Move (sem : Fml → Set (Part 𝔸 W Fml)) :
    Cfg 𝔸 S W Fml X → Part 𝔸 W Fml → MvLbl 𝔸 W Fml X → Cfg 𝔸 S W Fml X → Part 𝔸 W Fml → Prop
  | quiet {σ : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} : g'.2 = g.2 → Move sem σ g .quiet σ g'
  | node {σ : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml} {T' : Tbl 𝔸 W Fml} :
      EAct sem σ.toTbl g l T' g' → Disjoint l.new (σ.pool.dom ∪ σ.out.dom) →
      Move sem σ g (.node l) (σ.withTbl T') g'
  | cont {σ : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {t : 𝔸} {x : X} {p p' : Part 𝔸 W Fml} :
      σ.out.val t = some (x, p) → Join p (σ.tokPart t) p' → Join g p' g' →
      Move sem σ g (.cont t x p (σ.tok.val t)) ((σ.dropOut t).dropTok t) g'

/-- A run of the pool along a finite trace: steps of its threads, and the moves of the trace in
their order.  After a move the pool fits the part of the environment.  `D` is the names that the
pool knows: the names that a step makes avoid them, and the pool then knows what it has
learnt. -/
inductive Run (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) :
    Finset 𝔸 → Cfg 𝔸 S W Fml X → Part 𝔸 W Fml → List (MvLbl 𝔸 W Fml X × Part 𝔸 W Fml) →
      Finset 𝔸 → Cfg 𝔸 S W Fml X → Part 𝔸 W Fml → Prop
  | nil {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} : Run M sem D σ g [] D σ g
  | step {D D' B N : Finset 𝔸} {σ σ₁ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {t : 𝔸}
      {e : List (MvLbl 𝔸 W Fml X × Part 𝔸 W Fml)} :
      Step M sem σ g t B N σ₁ → Disjoint B D → Run M sem (D ∪ N) σ₁ g e D' σ' g' →
      Run M sem D σ g e D' σ' g'
  | move {D D' : Finset 𝔸} {σ σ₁ σ' : Cfg 𝔸 S W Fml X} {g g₁ g' : Part 𝔸 W Fml}
      {l : MvLbl 𝔸 W Fml X} {e : List (MvLbl 𝔸 W Fml X × Part 𝔸 W Fml)} :
      Move sem σ g l σ₁ g₁ → Fits sem σ₁ g₁ → Run M sem D σ₁ g₁ e D' σ' g' →
      Run M sem D σ g ((l, g₁) :: e) D' σ' g'

end Parts

end Pool

end SSA

module

public import Silmaril.SSA.KrishnaswamiPoolLazySeen.Thread.PoolLazy.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazy.lean
   Revision 2a3fbcd13e38ad185ed8acbcb285670799c42afa. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V2a3fbcd1.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- A state of the rest layer of the lazy environment. -/
structure LzSt (𝔸 : Type u) (S : ActSig.{u}) (W Fml X Q : Type u) : Type u where
  /-- the pool of the rest; its table is the own table -/
  pool : Cfg 𝔸 S W Fml X
  /-- the product of the parts of the pool with the part of `E` -/
  prod : Part 𝔸 W Fml
  /-- the state of `E` -/
  env : Q
  /-- the stand-ins that are made and not bound -/
  wait : Finset 𝔸
  /-- the names of the entries that the threads of the rest have made -/
  priv : Finset 𝔸
  /-- the bindings made: a stand-in, and the name that it was bound to -/
  bound : List (𝔸 × 𝔸)
  /-- the names that the environment has seen: those of the start, those made, and those of the labels
  of its moves -/
  seen : Finset 𝔸
  /-- the tokens that are parked: the run token of a thread whose `stop` was deferred, the cell of a
  private copy of a lock that was destroyed, the handle of a private copy of a thread that was joined
  or detached.  They are in the rest slot of the pool of the rest; this field records them -/
  park : Part 𝔸 W Fml

namespace LzSt

variable {Q : Type u}

instance [MulAction (FinPerm 𝔸) Q] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] : SMul (FinPerm 𝔸) (LzSt 𝔸 S W Fml Y Q) where
  smul π x := ⟨π • x.pool, π • x.prod, π • x.env, x.wait.map π.toEmbedding,
    x.priv.map π.toEmbedding, x.bound.map fun b => (π b.1, π b.2), x.seen.map π.toEmbedding,
    π • x.park⟩

/-- The part shown: the product without the tokens of the entries that the rest made, and with the
cells of the private copies of locks as held. -/
def shown (x : LzSt 𝔸 S W Fml Y Q) : Part 𝔸 W Fml :=
  markHeld (x.pool.lk.dom \ x.priv) (stripTok x.priv x.prod)

/-- The state with no thread of the rest, no entry, no stand-in and no binding, which has seen the
names of `sn`. -/
def start (S : ActSig.{u}) (Y : Type u) (g : Part 𝔸 W Fml) (q : Q) (sn : Finset 𝔸) :
    LzSt 𝔸 S W Fml Y Q :=
  ⟨⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩, g, q, ∅, ∅, [], sn, emp⟩

end LzSt

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

omit [Infinite 𝔸] in
theorem LzSt.smul_def {Q : Type u} [MulAction (FinPerm 𝔸) Q] (π : FinPerm 𝔸)
    (x : LzSt 𝔸 S W Fml Y Q) :
    π • x = ⟨π • x.pool, π • x.prod, π • x.env, x.wait.map π.toEmbedding,
      x.priv.map π.toEmbedding, x.bound.map fun b => (π b.1, π b.2), x.seen.map π.toEmbedding,
    π • x.park⟩ :=
  rfl

instance LzSt.instMulAction {Q : Type u} [MulAction (FinPerm 𝔸) Q] :
    MulAction (FinPerm 𝔸) (LzSt 𝔸 S W Fml Y Q) where
  one_smul x := by
    obtain ⟨σ, g, q, V, P, bd, sn, k⟩ := x
    rw [LzSt.smul_def]
    simp only [SSA.SC.Pool.FinPerm.map_one_lib, one_smul, FinPerm.one_apply, Prod.mk.eta, List.map_id']
  mul_smul π ρ x := by
    rw [LzSt.smul_def, LzSt.smul_def, LzSt.smul_def, SSA.SC.Pool.FinPerm.map_mul_lib, SSA.SC.Pool.FinPerm.map_mul_lib,
      SSA.SC.Pool.FinPerm.map_mul_lib, mul_smul, mul_smul, mul_smul, mul_smul, List.map_map]
    rfl

variable {M : Machine 𝔸 S W}

/-- What a step in the own table is, beside a plain step: the table that the step is done in, and the
token that is parked.  `plain`: the own table as it is, and nothing parked.  `deferRel`: the thread is
at `release ℓ`, the own table has no lock `ℓ` and `ℓ` is not an entry that the rest made; a private copy of
`ℓ`, as held, is put first.  `deferStop`: the thread `s` is at `stop` with its run token, the own table
has no thread `s` and `s` is not an entry that the rest made; a private copy of `s`, as running, is put
first, and the run token is parked.  `destroy`, `join`, `detach`: the thread is at that node on a private
copy that exists (a lock that is free, a thread that has stopped, a thread); the cell, as held, or the
handle is parked. -/
inductive OwnKind (σ₂ : Cfg 𝔸 S W Fml Y) (P : Finset 𝔸) (s : 𝔸) :
    Tbl 𝔸 W Fml → Part 𝔸 W Fml → Prop
  | plain : OwnKind σ₂ P s σ₂.toTbl emp
  | deferRel {ℓ : 𝔸} {R : Fml}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml} :
      σ₂.lk.val ℓ = none → ℓ ∉ P → σ₂.pool.val s = some (Tree.node ⟨.inr .release, ℓ⟩ κ, p) →
      OwnKind σ₂ P s (σ₂.toTbl.lkIns ℓ (R, .held)) emp
  | deferStop {Q : Fml}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
      {p : Part 𝔸 W Fml} :
      σ₂.th.val s = none → s ∉ P → σ₂.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p) →
      σ₂.tok.val s = some Q → OwnKind σ₂ P s (σ₂.toTbl.thIns s (Q, .running)) (runTok W s Q)
  | destroy {ℓ : 𝔸} {R : Fml} {r : Part 𝔸 W Fml}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml} :
      σ₂.lk.val ℓ = some (R, .free r) → ℓ ∉ P →
      σ₂.pool.val s = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ, p) →
      OwnKind σ₂ P s σ₂.toTbl (cell W ℓ (LCell.full true R))
  | join {a : 𝔸} {Q : Fml} {pq : Part 𝔸 W Fml}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml} :
      σ₂.th.val a = some (Q, .stopped pq) → a ∉ P →
      σ₂.pool.val s = some (Tree.node ⟨.inr .join, a⟩ κ, p) → OwnKind σ₂ P s σ₂.toTbl (hdl W a Q)
  | detach {a : 𝔸} {Q : Fml} {e : ThrE (Part 𝔸 W Fml)}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml} :
      σ₂.th.val a = some (Q, e) → a ∉ P →
      σ₂.pool.val s = some (Tree.node ⟨.inr .detach, a⟩ κ, p) → OwnKind σ₂ P s σ₂.toTbl (hdl W a Q)

/-- **A step of a thread of the rest**, as a move.  `G` is the names that the environment has for
good, and `Rs z r u` says that the result `z` with the part `r` may go on as the tree `u`.  The state
after has seen the names that the move makes and those of its label. -/
inductive LzThr (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) :
    LzSt 𝔸 S W Fml Y E.Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml Z →
      LzSt 𝔸 S W Fml Y E.Q → Prop
  /-- a step that acts on the table of the pool that the environment is beside, or on no table: its
  label makes no entry -/
  | out {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {g₁ g₁' k : Part 𝔸 W Fml} {q : E.Q} {s : 𝔸}
      {B N V P sn : Finset 𝔸} {bd : List (𝔸 × 𝔸)} {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y} :
      LRel NoRes l l₀ → BStep M sem σ₂ s B N l₀ σ₂' → l₀.made = ∅ →
      (∀ (ℓ : 𝔸) (r : Part 𝔸 W Fml), l₀ = .node (.release ℓ r) → σ₂.lk.val ℓ = none) →
      BigJoin (σ₂'.part (E.part q)) σ₂'.slots g₁' →
      LzThr M sem E G Rs ⟨σ₂, g₁, q, V, P, bd, sn, k⟩ B N l
        ⟨σ₂', g₁', q, V, P, bd, sn ∪ B ∪ l.names, k⟩
  /-- a step in the own table, which is not an action of the model, of a kind of `OwnKind`; the
  token `k₀` that it parks is joined to the rest slot and to `park`.  The tokens of the part shown do
  not change: a quiet move.  The names that the step makes are names of entries of the own table -/
  | own {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {T₁ : Tbl 𝔸 W Fml} {k₀ k k' r' g₁ g₁' : Part 𝔸 W Fml} {q : E.Q}
      {s : 𝔸} {B N V P sn : Finset 𝔸} {bd : List (𝔸 × 𝔸)} :
      OwnKind σ₂ P s T₁ k₀ → Step M sem (σ₂.withTbl T₁) (E.part q) s B N σ₂' →
      (∀ (k : S.Kind) (v : S.Arg k)
        (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
        σ₂.pool.val s ≠ some (Tree.node ⟨.inl k, v⟩ κ, p)) →
      Join σ₂'.rest k₀ r' → Join k k₀ k' →
      BigJoin ((σ₂'.setRest r').part (E.part q)) (σ₂'.setRest r').slots g₁' →
      (LzSt.shown (⟨σ₂'.setRest r', g₁', q, V, P ∪ B, bd, sn ∪ B, k'⟩ : LzSt 𝔸 S W Fml Y E.Q)).2 =
        (LzSt.shown (⟨σ₂, g₁, q, V, P, bd, sn, k⟩ : LzSt 𝔸 S W Fml Y E.Q)).2 →
      (∀ s₁ : Finset 𝔸, Supports (↑s₁ : Set 𝔸) σ₂ →
        Supports (↑s₁ : Set 𝔸) T₁ ∧ supp k₀ ⊆ s₁) →
      LzThr M sem E G Rs ⟨σ₂, g₁, q, V, P, bd, sn, k⟩ B N .quiet
        ⟨σ₂'.setRest r', g₁', q, V, P ∪ B, bd, sn ∪ B, k'⟩
  /-- a result leaves the outbox of the pool: a tree `u` with `Rs z r u` is a new thread of the rest,
  with the part of the result and the run token of the thread.  The move names the set `B` as made:
  the stand-ins.  The tree has the names of the state before, those that the label gives, and the
  stand-ins -/
  | resume {σ₂ : Cfg 𝔸 S W Fml Y} {g₁ g₁' k : Part 𝔸 W Fml} {q : E.Q} {s : 𝔸} {z : Z}
      {r : Part 𝔸 W Fml} {o : Option Fml} {u : Tree (thrSigF 𝔸 Fml S).R Y} {B V P sn : Finset 𝔸}
      {bd : List (𝔸 × 𝔸)} :
      s ∉ σ₂.pool.dom → s ∉ σ₂.out.dom → Rs z r u →
      (∀ s₁ : Finset 𝔸, G ⊆ s₁ →
        Supports (↑s₁ : Set 𝔸) (⟨σ₂, g₁, q, V, P, bd, sn, k⟩ : LzSt 𝔸 S W Fml Y E.Q) →
        Supports (↑(s₁ ∪ B ∪ (MvLbl.cont s z r o : MvLbl 𝔸 W Fml Z).given) : Set 𝔸) u) →
      BigJoin (((σ₂.setThr s u r).putTok s o).part (E.part q))
        ((σ₂.setThr s u r).putTok s o).slots g₁' →
      LzThr M sem E G Rs ⟨σ₂, g₁, q, V, P, bd, sn, k⟩ B B (.cont s z r o)
        ⟨(σ₂.setThr s u r).putTok s o, g₁', q, V ∪ B, P, bd,
          sn ∪ B ∪ (MvLbl.cont s z r o : MvLbl 𝔸 W Fml Z).names, k⟩

/-- **A private copy is put in the table of the pool**: the move with the label of the `release`, or of
the `stop`, that was deferred.  The copy leaves the own table.  The state after has seen the names of the
label. -/
inductive LzPub (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y) :
    LzSt 𝔸 S W Fml Y E.Q → MvLbl 𝔸 W Fml Z → LzSt 𝔸 S W Fml Y E.Q → Prop
  /-- a lock that is free in the own table, and is not an entry that the rest made -/
  | rel {σ₂ : Cfg 𝔸 S W Fml Y} {g₁ g₁' k : Part 𝔸 W Fml} {q : E.Q} {ℓ : 𝔸} {R : Fml}
      {r : Part 𝔸 W Fml} {V P sn : Finset 𝔸} {bd : List (𝔸 × 𝔸)} :
      σ₂.lk.val ℓ = some (R, .free r) → ℓ ∉ P →
      BigJoin ((σ₂.withTbl (σ₂.toTbl.lkDel ℓ)).part (E.part q))
        (σ₂.withTbl (σ₂.toTbl.lkDel ℓ)).slots g₁' →
      LzPub sem E ⟨σ₂, g₁, q, V, P, bd, sn, k⟩ (.node (.release ℓ r))
        ⟨σ₂.withTbl (σ₂.toTbl.lkDel ℓ), g₁', q, V, P, bd,
          sn ∪ (MvLbl.node (.release ℓ r) : MvLbl 𝔸 W Fml Z).names, k⟩
  /-- a thread that has stopped in the own table, and has an entry in the table of the pool: its
  run token is taken back from the rest slot and from `park`, and its part leaves.  The part has no
  token of an entry that the rest made: the move to the table of the pool asks it, and with it a copy
  of a thread that the table of the pool has not is put only if its part is empty -/
  | stop {σ₂ : Cfg 𝔸 S W Fml Y} {g₁ g₁' k k₁ : Part 𝔸 W Fml} {q : E.Q} {a : 𝔸} {Q : Fml}
      {p r₁ : Part 𝔸 W Fml} {V P sn : Finset 𝔸} {bd : List (𝔸 × 𝔸)} :
      σ₂.th.val a = some (Q, .stopped p) → a ∉ P → stripTok P p = p →
      Join r₁ (runTok W a Q) σ₂.rest →
      Join k₁ (runTok W a Q) k →
      BigJoin (((σ₂.withTbl (σ₂.toTbl.thDel a)).setRest r₁).part (E.part q))
        ((σ₂.withTbl (σ₂.toTbl.thDel a)).setRest r₁).slots g₁' →
      LzPub sem E ⟨σ₂, g₁, q, V, P, bd, sn, k⟩ (.node (.stop a p))
        ⟨(σ₂.withTbl (σ₂.toTbl.thDel a)).setRest r₁, g₁', q, V, P, bd,
          sn ∪ (MvLbl.node (.stop a p) : MvLbl 𝔸 W Fml Z).names, k₁⟩

/-- **The rest layer of the lazy environment**: `E` with the rest of a loop beside it.  A step of a thread
of the rest is a move, which may be marked at the states of `E` in `F`.  A private copy is put by a
move that is not marked.  A move of `E` is its move beside the rest (`BsEnv`), with the pool of the rest
unchanged: no result of the rest is taken.  The label of a move names no name of `wait`, of the state
before or of the state after.  No label of a step of a thread of the rest, or of a private copy that is
put, names a name of `hid` of the state of `E`; the moves of `E` may.  A move puts the names that it
makes and those of its label in `seen`. -/
def Env.rest (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (hid : E.Q → Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop) :
    SSA.Pool.Env 𝔸 W Fml Z where
  Q := LzSt 𝔸 S W Fml Y E.Q
  part x := x.shown
  move x B N l acc x' :=
    ((LzThr M sem E G Rs x B N l x' ∧ (acc = true → F x.env) ∧ Disjoint l.names (hid x.env)) ∨
      (LzPub sem E x l x' ∧ B = ∅ ∧ N = ∅ ∧ acc = false ∧ Disjoint l.names (hid x.env)) ∨
      ∃ l₀, LRel NoRes l l₀ ∧
        BsEnv sem E (x.pool, x.prod, x.env) B N l₀ acc (x'.pool, x'.prod, x'.env) ∧
        x'.pool = x.pool ∧ x'.wait = x.wait ∧ x'.priv = x.priv ∧ x'.bound = x.bound ∧
        x'.seen = x.seen ∪ B ∪ l.names ∧ x'.park = x.park) ∧
    Disjoint l.names x.wait ∧ Disjoint l.names x'.wait

instance Env.restMulAction (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (hid : E.Q → Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop) :
    MulAction (FinPerm 𝔸) (Env.rest M sem E G hid Rs F).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (LzSt 𝔸 S W Fml Y E.Q))

/-! ## The bindings -/

/-- The state after the stand-in `w` is bound to the name `u`: the state renamed by the swap of the
two, with `u` no more a stand-in, and the binding recorded. -/
def LzSt.bind {Q : Type u} [MulAction (FinPerm 𝔸) Q] (w u : 𝔸) (x : LzSt 𝔸 S W Fml Y Q) :
    LzSt 𝔸 S W Fml Y Q :=
  ⟨FinPerm.swap w u • x.pool, FinPerm.swap w u • x.prod, FinPerm.swap w u • x.env,
    (x.wait.map (FinPerm.swap w u).toEmbedding).erase u, x.priv.map (FinPerm.swap w u).toEmbedding,
    (w, u) :: x.bound.map fun b => (FinPerm.swap w u b.1, FinPerm.swap w u b.2),
    x.seen.map (FinPerm.swap w u).toEmbedding, FinPerm.swap w u • x.park⟩

/-- **The bindings at a label**: `y` is `x` after one or more bindings.  A stand-in of `wait` is bound to
a name that the label gives and that some support of the state has not, so a name that the environment
has not seen.  The label names no name of `wait`. -/
inductive LzBd {Q : Type u} [MulAction (FinPerm 𝔸) Q] :
    LzSt 𝔸 S W Fml Y Q → MvLbl 𝔸 W Fml Z → LzSt 𝔸 S W Fml Y Q → Prop
  | one {x : LzSt 𝔸 S W Fml Y Q} {l : MvLbl 𝔸 W Fml Z} {w u : 𝔸} :
      w ∈ x.wait → u ∈ l.given → (∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀) →
      Disjoint l.names x.wait → LzBd x l (x.bind w u)
  | more {x y : LzSt 𝔸 S W Fml Y Q} {l : MvLbl 𝔸 W Fml Z} {w u : 𝔸} :
      LzBd x l y → w ∈ y.wait → u ∈ l.given →
      (∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) y ∧ u ∉ s₀) → LzBd x l (y.bind w u)

/-- **The lazy environment**: the rest layer, with bindings. -/
def Env.lazy (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (hid : E.Q → Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop) :
    SSA.Pool.Env 𝔸 W Fml Z :=
  (Env.rest M sem E G hid Rs F).late sem (LzBd (S := S) (W := W) (Fml := Fml) (Y := Y) (Z := Z))

instance Env.lazyMulAction (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (hid : E.Q → Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop) :
    MulAction (FinPerm 𝔸) (Env.lazy M sem E G hid Rs F).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸)
    (LzSt 𝔸 S W Fml Y E.Q ⊕ (LzSt 𝔸 S W Fml Y E.Q × Part 𝔸 W Fml)))

end SSA.V2a3fbcd1.SC.Pool

module

public import Silmaril.SSA.KrishnaswamiLazyBackOk.Thread.PoolLazy.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazy.lean
   Revision e2a996fe3f3f08d3454da360d261b7ca5561746a. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u
namespace SSA.Ve2a996fe.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open scoped Pointwise ProdAlg

export _root_.SSA.V2a3fbcd1.SC.Pool (LzSt OwnKind LzBd LzPub)
namespace LzSt
export _root_.SSA.V2a3fbcd1.SC.Pool.LzSt (start smul_def supports_iff)
end LzSt

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable {Q : Type u}

/-- The part shown: the product without the tokens of the entries that the rest made, and with the
cells of the private copies of locks that are free in the own table as held.  A copy that is held
is not marked: while a held share of its cell is in the rest, the product has the cell held already,
and when that share has left the rest, the product does not have the cell held. -/
def LzSt.shown (x : LzSt 𝔸 S W Fml Y Q) : Part 𝔸 W Fml :=
  markHeld ((x.pool.lk.dom \ x.priv).filter fun ℓ =>
      (x.pool.lk.val ℓ).map (fun e => e.2.isHeld) = some false)
    (stripTok x.priv x.prod)

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M : Machine 𝔸 S W}

/-- **A step of a thread of the rest**, as a move.  `G` is the names that the environment has for
good, and `Rs z r u` says that the result `z` with the part `r` may go on as the tree `u`.  The state
after has seen the names that the move makes and those of its label. -/
inductive LzThr (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) :
    LzSt 𝔸 S W Fml Y E.Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml Z →
      LzSt 𝔸 S W Fml Y E.Q → Prop
  /-- a step that acts on the table of the pool that the environment is beside, or on no table: its
  label makes no entry.  The part that a `stop` leaves has no token of an entry that the rest made: as
  for a private copy that is put (`LzPub.stop`), so a thread that the table of the pool has not stops
  by `out` only with the empty part -/
  | out {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {g₁ g₁' k : Part 𝔸 W Fml} {q : E.Q} {s : 𝔸}
      {B N V P sn : Finset 𝔸} {bd : List (𝔸 × 𝔸)} {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y} :
      LRel NoRes l l₀ → BStep M sem σ₂ s B N l₀ σ₂' → l₀.made = ∅ →
      (∀ (ℓ : 𝔸) (r : Part 𝔸 W Fml), l₀ = .node (.release ℓ r) → σ₂.lk.val ℓ = none) →
      (∀ (a : 𝔸) (p : Part 𝔸 W Fml), l₀ = .node (.stop a p) → stripTok P p = p) →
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

/-- **The rest layer of the lazy environment**: `E` with the rest of a loop beside it.  A step of a thread
of the rest is a move, which may be marked at the states of `E` in `F`.  A private copy is put by a
move that is not marked.  A move of `E` is its move beside the rest (`BsEnv`), with the pool of the rest
unchanged: no result of the rest is taken.  The label of a move names no name of `wait`, of the state
before or of the state after.  No label of a step of a thread of the rest, or of a private copy that is
put, names a name of `hid` of the state of `E`; the moves of `E` may.  A move puts the names that it
makes and those of its label in `seen`, and the names that it comes to know are among the names seen
after it: no name that a move says is known is bound to later.  The part that a `stop` leaves has no
token of an entry that the rest made, whoever stops. -/
def Env.rest (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (hid : E.Q → Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop) :
    SSA.Pool.Env 𝔸 W Fml Z where
  Q := LzSt 𝔸 S W Fml Y E.Q
  part x := (LzSt.shown x)
  move x B N l acc x' :=
    ((LzThr M sem E G Rs x B N l x' ∧ (acc = true → F x.env) ∧ Disjoint l.names (hid x.env)) ∨
      (LzPub sem E x l x' ∧ B = ∅ ∧ N = ∅ ∧ acc = false ∧ Disjoint l.names (hid x.env)) ∨
      ∃ l₀, LRel NoRes l l₀ ∧
        BsEnv sem E (x.pool, x.prod, x.env) B N l₀ acc (x'.pool, x'.prod, x'.env) ∧
        x'.pool = x.pool ∧ x'.wait = x.wait ∧ x'.priv = x.priv ∧ x'.bound = x.bound ∧
        x'.seen = x.seen ∪ B ∪ l.names ∧ x'.park = x.park) ∧
    Disjoint l.names x.wait ∧ Disjoint l.names x'.wait ∧ N ⊆ x'.seen ∧
    ∀ (a : 𝔸) (p : Part 𝔸 W Fml), l = .node (.stop a p) → stripTok x.priv p = p

instance Env.restMulAction (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (hid : E.Q → Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop) :
    MulAction (FinPerm 𝔸) (Env.rest M sem E G hid Rs F).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (LzSt 𝔸 S W Fml Y E.Q))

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

end

end SSA.Ve2a996fe.SC.Pool

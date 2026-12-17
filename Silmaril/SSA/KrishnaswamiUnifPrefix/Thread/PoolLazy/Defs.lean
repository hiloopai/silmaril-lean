module

public import Silmaril.SSA.KrishnaswamiPoolLiberal.Thread.PoolLiberal.Thms
public import Silmaril.SSA.KrishnaswamiUnifPrefix.Thread.PoolLate.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolResume.Thms
public import Silmaril.SSA.KrishnaswamiPoolScript.Thread.PoolUnifSecret.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazy.lean
   Revision dc3d317947fdbd82d63c40be66322a379f4c297c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

/-- Apply f to entries with keys in P, preserving the domain. -/
def FMap.mapOn {𝔸 : Type*} {β : Type*} [DecidableEq 𝔸] (m : FMap 𝔸 β) (P : Finset 𝔸)
    (f : β → β) : FMap 𝔸 β :=
  ⟨m.dom, fun a => if a ∈ P then (m.val a).map f else m.val a, fun a => by
    by_cases h : a ∈ P <;> simp [h, m.hdom]⟩

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- Show existing lock cells with keys in H as held. -/
def markHeld (H : Finset 𝔸) (g : Part 𝔸 W Fml) : Part 𝔸 W Fml :=
  (g.1, g.2.1, g.2.2.1.mapOn H fun c => c.setHeld true, g.2.2.2)

/-- State of the rest of the loop beside the underlying observer. -/
structure LzSt (𝔸 : Type u) (S : ActSig.{u}) (W Fml X Q : Type u) : Type u where
  /-- Pool of the rest, including its own table. -/
  pool : Cfg 𝔸 S W Fml X
  /-- Product of the pool parts and the observer part. -/
  prod : Part 𝔸 W Fml
  /-- Underlying observer state. -/
  env : Q
  /-- Stand-ins awaiting a binding. -/
  wait : Finset 𝔸
  /-- Keys of entries created by the rest. -/
  priv : Finset 𝔸
  /-- Recorded pairs of stand-ins and their replacements. -/
  bound : List (𝔸 × 𝔸)

namespace LzSt

variable {Q : Type u}

instance [MulAction (FinPerm 𝔸) Q] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] : SMul (FinPerm 𝔸) (LzSt 𝔸 S W Fml Y Q) where
  smul π x := ⟨π • x.pool, π • x.prod, π • x.env, x.wait.map π.toEmbedding,
    x.priv.map π.toEmbedding, x.bound.map fun b => (π b.1, π b.2)⟩

/-- Hide tokens for entries created by the rest and show locks copied from the outside table as held. -/
def shown (x : LzSt 𝔸 S W Fml Y Q) : Part 𝔸 W Fml :=
  markHeld (x.pool.lk.dom \ x.priv) (stripTok x.priv x.prod)

/-- Initialize the rest with an empty pool, table, waiting set and binding history. -/
def start (S : ActSig.{u}) (Y : Type u) (g : Part 𝔸 W Fml) (q : Q) : LzSt 𝔸 S W Fml Y Q :=
  ⟨⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩, g, q, ∅, ∅, []⟩

end LzSt

/-- Keep the table or add one absent entry for a held lock or a running thread. -/
def PrivExt (T T' : Tbl 𝔸 W Fml) : Prop :=
  T' = T ∨ (∃ ℓ R, T.lk.val ℓ = none ∧ T' = T.lkIns ℓ (R, .held)) ∨
    ∃ a Q, T.th.val a = none ∧ T' = T.thIns a (Q, .running)

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

omit [Infinite 𝔸] in
theorem LzSt.smul_def {Q : Type u} [MulAction (FinPerm 𝔸) Q] (π : FinPerm 𝔸)
    (x : LzSt 𝔸 S W Fml Y Q) :
    π • x = ⟨π • x.pool, π • x.prod, π • x.env, x.wait.map π.toEmbedding,
      x.priv.map π.toEmbedding, x.bound.map fun b => (π b.1, π b.2)⟩ :=
  rfl

instance LzSt.instMulAction {Q : Type u} [MulAction (FinPerm 𝔸) Q] :
    MulAction (FinPerm 𝔸) (LzSt 𝔸 S W Fml Y Q) where
  one_smul x := by
    obtain ⟨σ, g, q, V, P, bd⟩ := x
    rw [LzSt.smul_def]
    simp only [FinPerm.map_one_lib, one_smul, FinPerm.one_apply, Prod.mk.eta, List.map_id']
  mul_smul π ρ x := by
    rw [LzSt.smul_def, LzSt.smul_def, LzSt.smul_def, FinPerm.map_mul_lib, FinPerm.map_mul_lib,
      mul_smul, mul_smul, mul_smul, List.map_map]
    rfl

variable {M : Machine 𝔸 S W}

/-- Moves representing a step of the rest or a resumption permitted by Rs. -/
inductive LzThr (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) :
    LzSt 𝔸 S W Fml Y E.Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml Z →
      LzSt 𝔸 S W Fml Y E.Q → Prop
  /-- Expose a step whose label makes no entry. -/
  | out {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {g₁ g₁' : Part 𝔸 W Fml} {q : E.Q} {s : 𝔸}
      {B N V P : Finset 𝔸} {bd : List (𝔸 × 𝔸)} {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y} :
      LRel NoRes l l₀ → BStep M sem σ₂ s B N l₀ σ₂' → l₀.made = ∅ →
      BigJoin (σ₂'.part (E.part q)) σ₂'.slots g₁' →
      LzThr M sem E G Rs ⟨σ₂, g₁, q, V, P, bd⟩ B N l ⟨σ₂', g₁', q, V, P, bd⟩
  /-- Take a non-base step in the private table, possibly after adding a copy. Park a part while
  preserving the visible tokens. The resulting label is quiet. -/
  | own {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {T₁ : Tbl 𝔸 W Fml} {k r' g₁ g₁' : Part 𝔸 W Fml} {q : E.Q}
      {s : 𝔸} {B N V P : Finset 𝔸} {bd : List (𝔸 × 𝔸)} :
      PrivExt σ₂.toTbl T₁ → Step M sem (σ₂.withTbl T₁) (E.part q) s B N σ₂' →
      (∀ (k : S.Kind) (v : S.Arg k)
        (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
        σ₂.pool.val s ≠ some (Tree.node ⟨.inl k, v⟩ κ, p)) →
      Join σ₂'.rest k r' →
      BigJoin ((σ₂'.setRest r').part (E.part q)) (σ₂'.setRest r').slots g₁' →
      (LzSt.shown (⟨σ₂'.setRest r', g₁', q, V, P ∪ B, bd⟩ : LzSt 𝔸 S W Fml Y E.Q)).2 =
        (LzSt.shown (⟨σ₂, g₁, q, V, P, bd⟩ : LzSt 𝔸 S W Fml Y E.Q)).2 →
      (∀ s₁ : Finset 𝔸, Supports (↑s₁ : Set 𝔸) σ₂ →
        Supports (↑s₁ : Set 𝔸) T₁ ∧ supp k ⊆ s₁ ∪ B) →
      LzThr M sem E G Rs ⟨σ₂, g₁, q, V, P, bd⟩ B N .quiet ⟨σ₂'.setRest r', g₁', q, V, P ∪ B, bd⟩
  /-- Resume at an id absent from the rest pool and its outbox. Each support of the state containing
  G must support the new code after adding B and the names given by the continuation label. -/
  | resume {σ₂ : Cfg 𝔸 S W Fml Y} {g₁ g₁' : Part 𝔸 W Fml} {q : E.Q} {s : 𝔸} {z : Z}
      {r : Part 𝔸 W Fml} {o : Option Fml} {u : Tree (thrSigF 𝔸 Fml S).R Y} {B V P : Finset 𝔸}
      {bd : List (𝔸 × 𝔸)} :
      s ∉ σ₂.pool.dom → s ∉ σ₂.out.dom → Rs z r u →
      (∀ s₁ : Finset 𝔸, G ⊆ s₁ →
        Supports (↑s₁ : Set 𝔸) (⟨σ₂, g₁, q, V, P, bd⟩ : LzSt 𝔸 S W Fml Y E.Q) →
        Supports (↑(s₁ ∪ B ∪ (MvLbl.cont s z r o : MvLbl 𝔸 W Fml Z).given) : Set 𝔸) u) →
      BigJoin (((σ₂.setThr s u r).putTok s o).part (E.part q))
        ((σ₂.setThr s u r).putTok s o).slots g₁' →
      LzThr M sem E G Rs ⟨σ₂, g₁, q, V, P, bd⟩ B B (.cont s z r o)
        ⟨(σ₂.setThr s u r).putTok s o, g₁', q, V ∪ B, P, bd⟩

/-- Publish a deferred release or stop and remove the corresponding copy from the rest’s table. -/
inductive LzPub (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y) :
    LzSt 𝔸 S W Fml Y E.Q → MvLbl 𝔸 W Fml Z → LzSt 𝔸 S W Fml Y E.Q → Prop
  /-- Publish a free copied lock. -/
  | rel {σ₂ : Cfg 𝔸 S W Fml Y} {g₁ g₁' : Part 𝔸 W Fml} {q : E.Q} {ℓ : 𝔸} {R : Fml}
      {r : Part 𝔸 W Fml} {V P : Finset 𝔸} {bd : List (𝔸 × 𝔸)} :
      σ₂.lk.val ℓ = some (R, .free r) → ℓ ∉ P →
      BigJoin ((σ₂.withTbl (σ₂.toTbl.lkDel ℓ)).part (E.part q))
        (σ₂.withTbl (σ₂.toTbl.lkDel ℓ)).slots g₁' →
      LzPub sem E ⟨σ₂, g₁, q, V, P, bd⟩ (.node (.release ℓ r))
        ⟨σ₂.withTbl (σ₂.toTbl.lkDel ℓ), g₁', q, V, P, bd⟩
  /-- Publish a stopped thread and recover its run token. -/
  | stop {σ₂ : Cfg 𝔸 S W Fml Y} {g₁ g₁' : Part 𝔸 W Fml} {q : E.Q} {a : 𝔸} {Q : Fml}
      {p r₁ : Part 𝔸 W Fml} {V P : Finset 𝔸} {bd : List (𝔸 × 𝔸)} :
      σ₂.th.val a = some (Q, .stopped p) → a ∉ P → Join r₁ (runTok W a Q) σ₂.rest →
      BigJoin (((σ₂.withTbl (σ₂.toTbl.thDel a)).setRest r₁).part (E.part q))
        ((σ₂.withTbl (σ₂.toTbl.thDel a)).setRest r₁).slots g₁' →
      LzPub sem E ⟨σ₂, g₁, q, V, P, bd⟩ (.node (.stop a p))
        ⟨(σ₂.withTbl (σ₂.toTbl.thDel a)).setRest r₁, g₁', q, V, P, bd⟩
  /-- Recover the run token and retain the stopped part in the rest slot. -/
  | gone {σ₂ : Cfg 𝔸 S W Fml Y} {g₁ g₁' : Part 𝔸 W Fml} {q : E.Q} {a : 𝔸} {Q : Fml}
      {p r₁ r₂ : Part 𝔸 W Fml} {V P : Finset 𝔸} {bd : List (𝔸 × 𝔸)} :
      σ₂.th.val a = some (Q, .stopped p) → a ∉ P → Join r₁ (runTok W a Q) σ₂.rest →
      Join r₁ p r₂ →
      BigJoin (((σ₂.withTbl (σ₂.toTbl.thDel a)).setRest r₂).part (E.part q))
        ((σ₂.withTbl (σ₂.toTbl.thDel a)).setRest r₂).slots g₁' →
      LzPub sem E ⟨σ₂, g₁, q, V, P, bd⟩ (.node (.stop a p))
        ⟨(σ₂.withTbl (σ₂.toTbl.thDel a)).setRest r₂, g₁', q, V, P, bd⟩

/-- Run the rest beside E. A move of E must preserve the rest pool. Every label avoids both waiting
sets. A publication is unmarked, and a rest step can be marked only at F. -/
def Env.rest (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop) :
    SSA.Pool.Env 𝔸 W Fml Z where
  Q := LzSt 𝔸 S W Fml Y E.Q
  part x := x.shown
  move x B N l acc x' :=
    ((LzThr M sem E G Rs x B N l x' ∧ (acc = true → F x.env)) ∨
      (LzPub sem E x l x' ∧ B = ∅ ∧ N = ∅ ∧ acc = false) ∨
      ∃ l₀, LRel NoRes l l₀ ∧
        BsEnv sem E (x.pool, x.prod, x.env) B N l₀ acc (x'.pool, x'.prod, x'.env) ∧
        x'.pool = x.pool ∧ x'.wait = x.wait ∧ x'.priv = x.priv ∧ x'.bound = x.bound) ∧
    Disjoint l.names x.wait ∧ Disjoint l.names x'.wait

instance Env.restMulAction (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop) :
    MulAction (FinPerm 𝔸) (Env.rest M sem E G Rs F).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (LzSt 𝔸 S W Fml Y E.Q))

/-- Swap w and u throughout the state, remove u from the renamed waiting set and record the pair. -/
def LzSt.bind {Q : Type u} [MulAction (FinPerm 𝔸) Q] (w u : 𝔸) (x : LzSt 𝔸 S W Fml Y Q) :
    LzSt 𝔸 S W Fml Y Q :=
  ⟨FinPerm.swap w u • x.pool, FinPerm.swap w u • x.prod, FinPerm.swap w u • x.env,
    (x.wait.map (FinPerm.swap w u).toEmbedding).erase u, x.priv.map (FinPerm.swap w u).toEmbedding,
    (w, u) :: x.bound.map fun b => (FinPerm.swap w u b.1, FinPerm.swap w u b.2)⟩

/-- Bind one or more waiting names at a single label. Each replacement is given by the label and omitted
by some finite support of the current state. -/
inductive LzBd {Q : Type u} [MulAction (FinPerm 𝔸) Q] :
    LzSt 𝔸 S W Fml Y Q → MvLbl 𝔸 W Fml Z → LzSt 𝔸 S W Fml Y Q → Prop
  | one {x : LzSt 𝔸 S W Fml Y Q} {l : MvLbl 𝔸 W Fml Z} {w u : 𝔸} :
      w ∈ x.wait → u ∈ l.given → (∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀) →
      Disjoint l.names x.wait → LzBd x l (x.bind w u)
  | more {x y : LzSt 𝔸 S W Fml Y Q} {l : MvLbl 𝔸 W Fml Z} {w u : 𝔸} :
      LzBd x l y → w ∈ y.wait → u ∈ l.given →
      (∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) y ∧ u ∉ s₀) → LzBd x l (y.bind w u)

/-- The rest layer with late bindings as the outermost layer. -/
def Env.lazy (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop) :
    SSA.Pool.Env 𝔸 W Fml Z :=
  (Env.rest M sem E G Rs F).late sem (LzBd (S := S) (W := W) (Fml := Fml) (Y := Y) (Z := Z))

instance Env.lazyMulAction (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop) :
    MulAction (FinPerm 𝔸) (Env.lazy M sem E G Rs F).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸)
    (LzSt 𝔸 S W Fml Y E.Q ⊕ (LzSt 𝔸 S W Fml Y E.Q × Part 𝔸 W Fml)))

end SC.Pool

end SSA

namespace SSA.Pool.Env
export _root_.SSA.SC.Pool.Env (rest restMulAction lazy lazyMulAction)
end SSA.Pool.Env

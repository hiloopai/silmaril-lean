module

public import Silmaril.SSA.Krishnaswami.Thread.PoolSide.Thms
public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBeside.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Side by side (lab-assertions-monad.md 4.6, Lemma 2)

"A run of `π₁ ∪ π₂` along `e` is a run of `π₁` along `e₁`, where `e₁` is `e` with the steps of `π₂` as moves; and such
a run is a run of `π₁ ∪ π₂`."

* `NodeOf c l B N c'`: the tree `c` is at a node of the table other than `fork` and `stop`, with the label
  `l`.  `Step.of_nodeOf`: the step of that node.
* `BStep M sem σ₂ s B N l σ₂'`: a step of the thread `s` of the pool `σ₂`, as a move with the label `l`.  It
  does not look at the table or at the rest of the state: a step at an action of the model is
  a step from the part of the thread with some frame, and a step at a node is one that some
  table allows.  At an action the move is quiet; at a node it is the move of that node; a `ret`
  is quiet.  A `stop` is the node `stop`, with an entry or with none: with none the part goes to the
  rest of `σ₂`.
* `Env.beside M sem E F`: the environment `E` with a pool beside it.  A state has the pool `σ₂`, the product
  `g₁` of its parts with the part of `E`, and the state of `E`.  Its moves are the steps of `σ₂` (`BsThr`), which
  may be marked at the states of `E` in `F`, and the moves of `E` (`BsEnv`).  A move of `E` that takes a result
  of `σ₂` is quiet.
* `W3 M sem E`: the states of a pool `σ₁` beside that environment, with the steps of `σ₁`, the steps of `σ₂`
  and the moves of `E`.  `sys_beside`: with the steps of `σ₂` as moves it is the system of `σ₁` beside
  `E.beside M sem F`.
* `JRel sem E`: a state of the pool `σ` beside `E`, and a state of `σ₁` beside `E` with `σ₂`: `σ` is `σ₁` and `σ₂` side by
  side.  The second knows the names that the first knows, and the ids of `σ₂`.
* `split_sim`, `merge_sim`: **(P2).**  The two systems simulate each other.  From `σ` to `σ₁` the names known
  are the same, and the pool is good.  From `σ₁` to `σ` an action of `σ₂` is a step by `PersAct.move`, and
  the names known may be fewer.
* `beside_split`, `beside_merge`: (P2), for runs.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## The nodes of the table -/

/-- The tree `c` is at a node of the table other than `fork` and `stop`: the label of the node, the
names that it makes, the names that the thread learns, and the tree after. -/
inductive NodeOf : Tree (thrSigF 𝔸 Fml S).R X → Lbl 𝔸 W Fml → Finset 𝔸 → Finset 𝔸 →
    Tree (thrSigF 𝔸 Fml S).R X → Prop
  | join {a : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {pq : Part 𝔸 W Fml} :
      NodeOf (Tree.node ⟨.inr .join, a⟩ κ) (.join a pq) ∅ (supp pq) (κ PUnit.unit)
  | detach {a : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X} :
      NodeOf (Tree.node ⟨.inr .detach, a⟩ κ) (.detach a) ∅ ∅ (κ PUnit.unit)
  | newlock {R : Fml} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, R⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {ℓ : 𝔸} {r : Part 𝔸 W Fml} :
      NodeOf (Tree.node ⟨.inr .newlock, R⟩ κ) (.newlock ℓ R r) {ℓ} {ℓ} (κ ℓ)
  | acquire {ℓ : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {r : Part 𝔸 W Fml} :
      NodeOf (Tree.node ⟨.inr .acquire, ℓ⟩ κ) (.acquire ℓ r) ∅ (supp r) (κ PUnit.unit)
  | release {ℓ : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {r : Part 𝔸 W Fml} :
      NodeOf (Tree.node ⟨.inr .release, ℓ⟩ κ) (.release ℓ r) ∅ ∅ (κ PUnit.unit)
  | destroy {ℓ : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {r : Part 𝔸 W Fml} :
      NodeOf (Tree.node ⟨.inr .destroy, ℓ⟩ κ) (.destroy ℓ r) ∅ (supp r) (κ PUnit.unit)

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-! ## A step of a thread, as a move -/

/-- A step of the thread `s` of the pool `σ₂`, as a move with the label `l`.  It does not look at the
table or at the rest of the state. -/
inductive BStep (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) :
    Cfg 𝔸 S W Fml X → 𝔸 → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X → Cfg 𝔸 S W Fml X → Prop
  /-- an action of the model: a step from the part of the thread with some frame, which does not
  fault from the part alone -/
  | base {σ₂ : Cfg 𝔸 S W Fml X} {s : 𝔸} {k : S.Kind} {v : S.Arg k}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
      {g₀ w : W} {B N : Finset 𝔸} {b : S.Ret k} {w' h' : W} :
      σ₂.pool.val s = some (Tree.node ⟨.inl k, v⟩ κ, p) → M.step ⟨k, v⟩ p.1 ≠ none →
      Join p.1 g₀ w → M.ActStep ⟨k, v⟩ w B b w' → Join h' g₀ w' → Disjoint B (supp v) →
      supp b ∪ supp h' ⊆ N →
      BStep M sem σ₂ s B N .quiet (σ₂.setThr s (κ b) (h', p.2))
  /-- `fork[P, Q]`: the child has the run token -/
  | fork {σ₂ : Cfg 𝔸 S W Fml X} {s : 𝔸} {P Q : Fml}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {p pc pp pp' : Part 𝔸 W Fml} {a : 𝔸} {T₀ T₀' : Tbl 𝔸 W Fml} :
      σ₂.pool.val s = some (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p) → Precise sem P → pc ∈ sem P →
      Join pc pp p → a ∉ σ₂.pool.dom → a ∉ σ₂.out.dom → TAct sem T₀ pp (.fork a Q) T₀' pp' →
      BStep M sem σ₂ s {a} {a} (.node (.fork a Q))
        (((σ₂.setThr a (κ (Sum.inr PUnit.unit)) pc).setThr s (κ (Sum.inl a)) pp').setTok a Q)
  /-- `stop`, for a thread with an entry: the thread has its run token, and its part is of the
  formula -/
  | stop {σ₂ : Cfg 𝔸 S W Fml X} {s : 𝔸}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {p : Part 𝔸 W Fml} {Q : Fml} :
      σ₂.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p) → σ₂.tok.val s = some Q →
      p ∈ sem Q → BStep M sem σ₂ s ∅ ∅ (.node (.stop s p)) ((σ₂.dropThr s).dropTok s)
  /-- `stop`, for a thread with no entry: the part goes to the rest -/
  | stopRest {σ₂ : Cfg 𝔸 S W Fml X} {s : 𝔸}
      {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {p r' : Part 𝔸 W Fml} {Q : Fml} :
      σ₂.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p) → σ₂.tok.val s = some Q →
      p ∈ sem Q → Join p σ₂.rest r' →
      BStep M sem σ₂ s ∅ ∅ (.node (.stop s p)) (((σ₂.dropThr s).setRest r').dropTok s)
  /-- `ret x` -/
  | ret {σ₂ : Cfg 𝔸 S W Fml X} {s : 𝔸} {x : X} {p : Part 𝔸 W Fml} :
      σ₂.pool.val s = some (Tree.ret x, p) →
      BStep M sem σ₂ s ∅ ∅ .quiet ((σ₂.dropThr s).putOut s x p)
  /-- another node of the table -/
  | node {σ₂ : Cfg 𝔸 S W Fml X} {s : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
      {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml} {B N : Finset 𝔸} {T₀ T₀' : Tbl 𝔸 W Fml} :
      σ₂.pool.val s = some (c, p) → NodeOf c l B N c' → TAct sem T₀ p l T₀' p' →
      BStep M sem σ₂ s B N (.node l) (σ₂.setThr s c' p')

/-! ## The environment with a pool beside it -/

/-- A step of a thread of the pool beside `E`, as a move.  The product of the parts of the pool
with the part of `E` is defined after it. -/
inductive BsThr (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) :
    Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X →
      Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q → Prop
  | mk {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {g₁ g₁' : Part 𝔸 W Fml} {q : E.Q} {s : 𝔸} {B N : Finset 𝔸}
      {l : MvLbl 𝔸 W Fml X} :
      BStep M sem σ₂ s B N l σ₂' → BigJoin (σ₂'.part (E.part q)) σ₂'.slots g₁' →
      BsThr M sem E (σ₂, g₁, q) B N l (σ₂', g₁', q)

/-- A move of `E`, with a pool beside it.  The label can be a move of `E` alone, and the thread
that a node makes is not one of the pool.  A move that takes a result of the pool, with the run
token of its thread, is quiet. -/
inductive BsEnv (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) :
    Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X → Bool →
      Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q → Prop
  | env {σ₂ : Cfg 𝔸 S W Fml X} {g₁ g₁' : Part 𝔸 W Fml} {q q' : E.Q} {B N : Finset 𝔸}
      {l : MvLbl 𝔸 W Fml X} {acc : Bool} :
      E.move q B N l acc q' →
      (∀ l₀, l = .node l₀ → Disjoint l₀.new (σ₂.pool.dom ∪ σ₂.out.dom)) →
      MvOk sem (E.part q) l (E.part q') → BigJoin (σ₂.part (E.part q')) σ₂.slots g₁' →
      BsEnv sem E (σ₂, g₁, q) B N l acc (σ₂, g₁', q')
  | take {σ₂ : Cfg 𝔸 S W Fml X} {g₁ : Part 𝔸 W Fml} {q q' : E.Q} {B N : Finset 𝔸} {acc : Bool}
      {s : 𝔸} {x : X} {r r' : Part 𝔸 W Fml} :
      E.move q B N (.cont s x r (σ₂.tok.val s)) acc q' → σ₂.out.val s = some (x, r) →
      Join r (σ₂.tokPart s) r' → Join (E.part q) r' (E.part q') →
      BigJoin (((σ₂.dropOut s).dropTok s).part (E.part q')) ((σ₂.dropOut s).dropTok s).slots g₁ →
      BsEnv sem E (σ₂, g₁, q) B N .quiet acc ((σ₂.dropOut s).dropTok s, g₁, q')

/-- The environment `E` with a pool beside it.  A state has the pool, the product of its parts with
the part of `E`, and the state of `E`.  A step of the pool is a move, which may be marked at the
states of `E` in `F`. -/
def Env.beside (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    (F : E.Q → Prop) : Env 𝔸 W Fml X where
  Q := Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q
  part x := x.2.1
  move x B N l acc x' := (BsThr M sem E x B N l x' ∧ (acc = true → F x.2.2)) ∨ BsEnv sem E x B N l acc x'

/-- The states of a pool `σ₁` beside `E` with a pool `σ₂`, with the steps of `σ₁`, the steps of `σ₂`, and the
moves of `E`. -/
def W3 (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) :
    Sys3 (Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)) where
  a := EStep M sem fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1
  b := EMove sem (fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1) (BsThr M sem E)
  m v acc v' := EMove sem (fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
    (fun x B N l x' => BsEnv sem E x B N l acc x') v v'
  bot₁ v := v.2.1.AtBot
  bot₂ v := v.2.2.1.AtBot

/-! ## The relation of the two readings -/

/-- A state of the pool `σ` beside `E`, and a state of `σ₁` beside `E` with `σ₂`: `σ` is `σ₁` and `σ₂` side by side, the
product of `σ₂` with the part of `E` is the part of the environment of `σ₁`, and `σ` fits.  The second
knows the names that the first knows, and the ids of `σ₂`. -/
inductive JRel (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q →
      Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q) → Prop
  | mk {D D₁ : Finset 𝔸} {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} {g₁ : Part 𝔸 W Fml} {q : E.Q} :
      Split σ σ₁ σ₂ → BigJoin (σ₂.part (E.part q)) σ₂.slots g₁ → Fits sem σ (E.part q) → D ⊆ D₁ →
      σ₂.pool.dom ∪ σ₂.out.dom ⊆ D₁ → JRel sem E (D, σ, q) (D₁, σ₁, (σ₂, g₁, q))

end Pool

end SSA

module

public import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Thms

/-! Recursive tree contexts in the concurrent semantics of Neel Krishnaswami.
A return on the right continues at another context address, even in a child. -/

@[expose] public section

namespace SSA.Pool.PoolTraces

universe u

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {A : Type u} [Nominal 𝔸 A]
  (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))

/-- A thread tree over the model's actions and thread primitives. -/
abbrev Tr (𝔸 Fml : Type u) (S : ActSig.{u}) (X : Type u) := Tree (thrSigF 𝔸 Fml S).R X

/-- A return postcondition indexed by the names known. -/
abbrev Post (𝔸 W Fml X : Type u) := Finset 𝔸 → Set (X × Part 𝔸 W Fml)

/-- A stop postcondition indexed by the names known. -/
abbrev Stops (𝔸 W Fml : Type u) := Finset 𝔸 → Set (Part 𝔸 W Fml)

/-- Typing invariant for a recursive context address. Child and parent can
have different postconditions. -/
abbrev Inv (𝔸 W Fml X A : Type u) :=
  Post 𝔸 W Fml X → Stops 𝔸 W Fml → Finset 𝔸 → A → Part 𝔸 W Fml → Prop

/-- A layer of a pair of filled trees. A prefix is an ordinary shared tree
or an ordered pair of fillings. The fork rule permits both threads to recur.
Only the *layer* has an inductive derivation. -/
inductive Layer (J : Inv 𝔸 W Fml X A) :
    Post 𝔸 W Fml X → Stops 𝔸 W Fml → Finset 𝔸 →
    Tr 𝔸 Fml S (X ⊕ A) → Tr 𝔸 Fml S (X ⊕ A) → Part 𝔸 W Fml → Prop
  | done {Q Sp} {D : Finset 𝔸} {p} {x : X} :
      Supports (↑D : Set 𝔸) x → (x, p) ∈ Q D →
      Layer J Q Sp D (Tree.ret (.inl x)) (Tree.ret (.inl x)) p
  | next {Q₀ Sp₀ Q Sp} {D₀ D : Finset 𝔸} {p} {a : A} :
      Supports (↑D₀ : Set 𝔸) a → J Q₀ Sp₀ D₀ a p → D₀ ⊆ D →
      (∀ B B', B ⊆ B' → Q₀ B ⊆ Q B') → (∀ B B', B ⊆ B' → Sp₀ B ⊆ Sp B') →
      Layer J Q Sp D (Tree.ret (.inr a)) (Tree.ret (.inr a)) p
  | seq {Z : Type u} [Nominal 𝔸 Z] {Q Sp} {D : Finset 𝔸} {p} {P : Post 𝔸 W Fml Z}
      {b b' : Tr 𝔸 Fml S Z} {k k' : Z → Tr 𝔸 Fml S (X ⊕ A)} :
      Monotone P → Monotone Sp →
      M.SafeD sem P Sp D b p → M.SafeD sem P Sp D b' p →
      (b = b' ∨ Pool.Le M sem D b b' p) →
      FunSupports (↑D : Set 𝔸) k → FunSupports (↑D : Set 𝔸) k' →
      (∀ D' z p', D ⊆ D' → Supports (↑D' : Set 𝔸) z → (z, p') ∈ P D' →
        Layer J Q Sp D' (k z) (k' z) p') →
      Layer J Q Sp D (Tree.bind b k) (Tree.bind b' k') p
  | fork {Q Sp} {D : Finset 𝔸} {p} {P R : Fml} {pc pp : Part 𝔸 W Fml}
      {k k' : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, R)⟩ → Tr 𝔸 Fml S (X ⊕ A)} :
      Precise sem P → pc ∈ sem P → Join pc pp p →
      Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .fork, (P, R)⟩ : (thrSigF 𝔸 Fml S).Act) k) →
      Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .fork, (P, R)⟩ : (thrSigF 𝔸 Fml S).Act) k') →
      (∀ a ∉ D, ∀ pc pp, pc ∈ sem P → Join pc pp p →
        Layer J (fun _ => ∅) (fun _ => sem R) (insert a D)
          (k (.inr PUnit.unit)) (k' (.inr PUnit.unit)) pc) →
      (∀ a ∉ D, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a R) pp' →
        Layer J Q Sp (insert a D) (k (.inl a)) (k' (.inl a)) pp') →
      Layer J Q Sp D (Tree.node (⟨.inr .fork, (P, R)⟩ : (thrSigF 𝔸 Fml S).Act) k)
        (Tree.node (⟨.inr .fork, (P, R)⟩ : (thrSigF 𝔸 Fml S).Act) k') p

/-- Closure of the typing invariant under one unfolding. -/
structure Recursive (J : Inv 𝔸 W Fml X A) (s : Finset 𝔸)
    (c c' : A → Tr 𝔸 Fml S (X ⊕ A)) : Prop where
  supports : FunSupports (↑s : Set 𝔸) c
  supports' : FunSupports (↑s : Set 𝔸) c'
  known : ∀ {Q Sp D a p}, J Q Sp D a p → s ⊆ D
  post : ∀ {Q Sp D a p}, J Q Sp D a p → Monotone Q ∧ Monotone Sp
  layer : ∀ {Q Sp D a p}, J Q Sp D a p → Layer M sem J Q Sp D (c a) (c' a) p

/-- The head of a possibly infinite tree. Its successors are addresses in
`A`, with no restriction on branching, depth or cycles. -/
inductive Head (𝔸 Fml : Type u) (S H : ActSig.{u}) (X A : Type u)
  | bot
  | ret (x : X)
  | node (α : (thrSigF 𝔸 Fml S).Act) (k : (thrSigF 𝔸 Fml S).R α → A)
  | hole (j : H.Kind) (γ : H.Arg j) (k : H.Ret j → A)

variable {H : ActSig.{u}} [∀ j, Nominal 𝔸 (H.Arg j)] [∀ j, Nominal 𝔸 (H.Ret j)]

/-- The body for one head. A filling returning immediately takes no pool step. -/
noncomputable def body (r : Fill 𝔸 S Fml H) : Head 𝔸 Fml S H X A → Tr 𝔸 Fml S (X ⊕ A)
  | .bot => ⊥
  | .ret x => Tree.ret (.inl x)
  | .node α k => Tree.node α fun z => Tree.ret (.inr (k z))
  | .hole j γ k => Tree.bind (r j γ) fun z => Tree.ret (.inr (k z))

/-- Substitute throughout the tree. The least solution also assigns meaning
to an infinite sequence of immediately returning holes. -/
noncomputable def plug (Φ : A → Head 𝔸 Fml S H X A) (r : Fill 𝔸 S Fml H) : A → Tr 𝔸 Fml S X :=
  Tree.dagger (fun a => body r (Φ a))

/-- Safety of one head relative to the typing invariant on its successors.
The ordinary rule checks a single action with the source safety predicate.
At fork the child has no final return and its own stop postcondition.
At a hole the same frame must be present at entry and at every exit. -/
inductive TypedHead (ty : HoleTy 𝔸 W Fml H) (J : Inv 𝔸 W Fml X A)
    (Q : Post 𝔸 W Fml X) (Sp : Stops 𝔸 W Fml) (D : Finset 𝔸) (p : Part 𝔸 W Fml) :
    Head 𝔸 Fml S H X A → Prop where
  | bot : TypedHead ty J Q Sp D p .bot
  | ret {x} : Supports (↑D : Set 𝔸) x → (x, p) ∈ Q D → TypedHead ty J Q Sp D p (.ret x)
  | node {α k} {P : Post 𝔸 W Fml A} :
      Monotone P → M.SafeD sem P Sp D (Tree.node α fun z => Tree.ret (k z)) p →
      (∀ D' a p', D ⊆ D' → Supports (↑D' : Set 𝔸) a → (a, p') ∈ P D' → J Q Sp D' a p') →
      TypedHead ty J Q Sp D p (.node α k)
  | fork {P R : Fml} {pc pp : Part 𝔸 W Fml}
      {k : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, R)⟩ → A} :
      Precise sem P → pc ∈ sem P → Join pc pp p →
      Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .fork, (P, R)⟩ : (thrSigF 𝔸 Fml S).Act)
        (fun z => Tree.ret (Sum.inr (k z) : X ⊕ A))) →
      (∀ a ∉ D, ∀ pc pp, pc ∈ sem P → Join pc pp p →
        J (fun _ => ∅) (fun _ => sem R) (insert a D) (k (.inr PUnit.unit)) pc) →
      (∀ a ∉ D, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a R) pp' →
        J Q Sp (insert a D) (k (.inl a)) pp') →
      TypedHead ty J Q Sp D p (.node ⟨.inr .fork, (P, R)⟩ k)
  | hole {j γ k} {p₁ f : Part 𝔸 W Fml} {P : Post 𝔸 W Fml (H.Ret j)} :
      Join p₁ f p → p₁ ∈ ty.pre j γ → supp γ ⊆ D → supp p₁ ⊆ D →
      Monotone P → (∀ i, Machine.framePostD (ty.post j γ) f i ⊆ P i) →
      FunSupports (↑D : Set 𝔸) k →
      (∀ D' z p', D ⊆ D' → Supports (↑D' : Set 𝔸) z → (z, p') ∈ P D' → J Q Sp D' (k z) p') →
      TypedHead ty J Q Sp D p (.hole j γ k)

/-- A coinductive typing certificate. The invariant may range over both
parent and child postconditions. No premise refers to the behavior of a
filled infinite tree. -/
structure Typed (ty : HoleTy 𝔸 W Fml H) (J : Inv 𝔸 W Fml X A) (s : Finset 𝔸)
    (Φ : A → Head 𝔸 Fml S H X A) : Prop where
  supports : ∀ r, Fill.Supports s r → FunSupports (↑s : Set 𝔸) (fun a => body r (Φ a))
  known : ∀ {Q Sp D a p}, J Q Sp D a p → s ⊆ D
  address : ∀ {Q Sp D a p}, J Q Sp D a p → Supports (↑D : Set 𝔸) a
  post : ∀ {Q Sp D a p}, J Q Sp D a p → Monotone Q ∧ Monotone Sp
  head : ∀ {Q Sp D a p}, J Q Sp D a p → TypedHead M sem ty J Q Sp D p (Φ a)

end SSA.Pool.PoolTraces

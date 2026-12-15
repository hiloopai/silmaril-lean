module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong6.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolFork.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolSeq.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolFrameRun.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolHoles.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Programs with holes, and substitution into them (notes/concurrent/model.md 5.12, (P4))

A program with holes is given here by what it is with its holes filled: a function from the
fillings of the holes to thread trees, built by the formers of trees.  So `Φ[r]` is `Φ r`.

* `Fill`: a filling: a tree for each hole `k` and each argument `γ` of it, with the results of the
  hole.  The holes are given by a signature `H`: a kind `k` of hole has the arguments `H.Arg k` and
  the results `H.Ret k`.
* `HoleTy`: the types of the holes: a precondition and a postcondition for each hole and argument.
  `Fill.Has`: a filling has the types: `r k γ` is safe with each part of the precondition, for the
  postcondition, and does not stop its thread.  `Fill.Le`, `Fill.Equiv`: `r k γ ≤ r' k γ`, and
  `r k γ ≃ r' k γ`, at each part of the precondition.
* `Holed M sem ty Φ Q Sp D p`: **`Φ` is a program with holes that is safe at the types `ty` of its
  holes**, with the part `p`, knowing `D`, for `Q` at `ret` and `Sp` at `stop`.  The least relation with
  a rule for each former:
  - `tree`: a tree with no hole, that is safe;
  - `hole`: the hole `k` at `γ`, from a part `p₁ · f` with `p₁` in the precondition, if `Q` has the exits of
    the postcondition beside `f`, and the names of `γ` and of `p₁` are known;
  - `bind`: `Φ ; Ψ`, with `Ψ z` a program with holes from each exit of `Φ`, and `Φ` not stopping its thread;
  - `fork`: `fork[P, Qf]` followed by a program with holes for the child, safe for `Qf` at `stop`, and one
    for the parent;
  - `loop`: the loop of a family of programs with holes, under an invariant;
  - `conseq`: weaker postconditions.
  `Holed.node`: a node other than `fork` and `stop` is `bind` after the tree of the node alone.
* `Holed.safe`: `Φ[r]` is safe, for a filling that has the types.
* `Holed.le`: **(P4), substitution.**  If `r` and `r'` have the types and `r ≤ r'` at each part of the
  preconditions, then `Φ[r] ≤ Φ[r']` at each part where `Φ` is safe at the types.  `Holed.equiv`: for `≃`.
  By induction on `Holed`; each rule is a congruence of `≤`: `Le.frame`, `LeS.bind_right` and
  `Le.bind_left`, `LeS.fork`, `Le.dagger`.
* `Tree.dagger_silent`: a path with infinitely many holes one after the other, whose fillings exit
  at once, is `⊥`: it is a loop whose rounds do nothing.

This is not every thread tree with one more kind of node.  A hole here is under finitely many
`fork`s, in the child: the rule `loop` is for a loop that the thread goes on with, as `Le.dagger` is, and a
child of a round does not go on with the loop.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]

/-! ## Fillings and the types of holes -/

variable (𝔸 S Fml H) in
/-- A filling of the holes of `H`: a thread tree for each hole and each argument of it, with the
results of the hole. -/
abbrev Fill : Type u := (k : H.Kind) → H.Arg k → Tree (thrSigF 𝔸 Fml S).R (H.Ret k)

/-- The names `s` support the filling. -/
def Fill.Supports (s : Finset 𝔸) (r : Fill 𝔸 S Fml H) : Prop :=
  ∀ k, FunSupports (↑s : Set 𝔸) (r k)

variable (𝔸 W Fml H) in
/-- The types of the holes: for each hole and argument, the parts of the precondition, and the
exits of the postcondition, which grow with the names known. -/
structure HoleTy where
  /-- the precondition -/
  pre : (k : H.Kind) → H.Arg k → Set (Part 𝔸 W Fml)
  /-- the postcondition -/
  post : (k : H.Kind) → H.Arg k → Finset 𝔸 → Set (H.Ret k × Part 𝔸 W Fml)

/-- The filling `r` has the types `ty`, with the support `s`: `r k γ` is safe with each part of the
precondition of `k` at `γ`, for its postcondition, knowing the names of `γ` and of the part, and it
does not stop its thread. -/
def Fill.Has (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (ty : HoleTy 𝔸 W Fml H)
    (s : Finset 𝔸) (r : Fill 𝔸 S Fml H) : Prop :=
  Fill.Supports s r ∧ ∀ k (γ : H.Arg k) D p, s ⊆ D → supp γ ⊆ D → supp p ⊆ D → p ∈ ty.pre k γ →
    M.SafeD sem (ty.post k γ) (fun _ => ∅) D (r k γ) p

/-- `r ≤ r'` at the types `ty`: `r k γ ≤ r' k γ` at each part of the precondition of `k` at `γ`. -/
def Fill.Le (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (ty : HoleTy 𝔸 W Fml H)
    (s : Finset 𝔸) (r r' : Fill 𝔸 S Fml H) : Prop :=
  ∀ k (γ : H.Arg k) D p, s ⊆ D → supp γ ⊆ D → supp p ⊆ D → p ∈ ty.pre k γ →
    Pool.Le M sem D (r k γ) (r' k γ) p

/-- `r ≃ r'` at the types `ty`: `r k γ ≃ r' k γ` at each part of the precondition of `k` at `γ`. -/
def Fill.Equiv (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (ty : HoleTy 𝔸 W Fml H)
    (s : Finset 𝔸) (r r' : Fill 𝔸 S Fml H) : Prop :=
  ∀ k (γ : H.Arg k) D p, s ⊆ D → supp γ ⊆ D → supp p ⊆ D → p ∈ ty.pre k γ →
    Pool.Equiv M sem D (r k γ) (r' k γ) p

/-! ## Programs with holes -/

/-- **`Φ` is a program with holes that is safe at the types `ty` of its holes**, with the part `p`,
knowing `D`, for `Q` at `ret` and `Sp` at `stop`.  `Φ` is a function of the filling, and `Φ r` is `Φ[r]`. -/
inductive Holed (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (ty : HoleTy 𝔸 W Fml H) :
    {X : Type u} → [Nominal 𝔸 X] → (Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X) →
    (Finset 𝔸 → Set (X × Part 𝔸 W Fml)) → (Finset 𝔸 → Set (Part 𝔸 W Fml)) → Finset 𝔸 →
    Part 𝔸 W Fml → Prop
  /-- a tree with no hole, that is safe -/
  | tree {X : Type u} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
      {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
      {c : Tree (thrSigF 𝔸 Fml S).R X} :
      M.SafeD sem Q Sp D c p → Holed M sem ty (fun _ => c) Q Sp D p
  /-- a hole: the part is `p₁ · f` with `p₁` in the precondition, `Q` has the exits of the
  postcondition beside `f`, and the names of the argument and of `p₁` are known -/
  | hole {k : H.Kind} {γ : H.Arg k} {Q : Finset 𝔸 → Set (H.Ret k × Part 𝔸 W Fml)}
      {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p p₁ f : Part 𝔸 W Fml} :
      Join p₁ f p → p₁ ∈ ty.pre k γ → supp γ ⊆ D → supp p₁ ⊆ D →
      (∀ D', Machine.framePostD (ty.post k γ) f D' ⊆ Q D') →
      Holed M sem ty (fun r => r k γ) Q Sp D p
  /-- `Φ ; Ψ`: `Φ` does not stop its thread, and `Ψ z` is a program with holes from each exit of `Φ` -/
  | bind {X Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Z] {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
      {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
      {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R Z}
      {Ψ : Z → Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X}
      {Q₁ : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {sΨ : Finset 𝔸} :
      (∀ D₁ D₂, D₁ ⊆ D₂ → Q₁ D₁ ⊆ Q₁ D₂) → (∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) → sΨ ⊆ D →
      (∀ (s : Finset 𝔸) (r : Fill 𝔸 S Fml H), Fill.Supports s r →
        FunSupports (↑(sΨ ∪ s) : Set 𝔸) fun z => Ψ z r) →
      Holed M sem ty Φ Q₁ (fun _ => ∅) D p →
      (∀ D' z p', D ⊆ D' →
        Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) → (z, p') ∈ Q₁ D' →
        Holed M sem ty (Ψ z) Q Sp D' p') →
      Holed M sem ty (fun r => Tree.bind (Φ r) fun z => Ψ z r) Q Sp D p
  /-- `fork[P, Qf]`: the child is a program with holes from the part in `P`, safe for `Qf` at `stop`;
  the parent is one from the other part and the handle -/
  | fork {X : Type u} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
      {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml} {P Qf : Fml}
      {K : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Fill 𝔸 S Fml H →
        Tree (thrSigF 𝔸 Fml S).R X}
      {sK : Finset 𝔸} {pc pp : Part 𝔸 W Fml} :
      Precise sem P → pc ∈ sem P → Join pc pp p → sK ⊆ D →
      Supports (↑D : Set 𝔸) (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) →
      (∀ (s : Finset 𝔸) (r : Fill 𝔸 S Fml H), Fill.Supports s r →
        FunSupports (↑(sK ∪ s) : Set 𝔸) fun b => K b r) →
      (∀ a ∉ D, ∀ pc pp, pc ∈ sem P → Join pc pp p →
        Holed M sem ty (K (Sum.inr PUnit.unit)) (fun _ => ∅) (fun _ => sem Qf) (insert a D) pc) →
      (∀ a ∉ D, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
        Holed M sem ty (K (Sum.inl a)) Q Sp (insert a D) pp') →
      Holed M sem ty (fun r => Tree.node ⟨.inr .fork, (P, Qf)⟩ fun b => K b r) Q Sp D p
  /-- a loop under an invariant `J`: each round is a program with holes from each part of `J`, for
  `Q` where it exits and `J` where it goes on; it does not stop its thread -/
  | loop {Y A : Type u} [Nominal 𝔸 Y] [Nominal 𝔸 A] {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
      {D : Finset 𝔸} {p : Part 𝔸 W Fml}
      {C : A → Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
      {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sC : Finset 𝔸} {a : A} :
      (∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂) → sC ⊆ D →
      (∀ (s : Finset 𝔸) (r : Fill 𝔸 S Fml H), Fill.Supports s r →
        FunSupports (↑(sC ∪ s) : Set 𝔸) fun a => C a r) →
      (∀ D' a p', sC ⊆ D' →
        Supports (↑D' : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p') ∈ J D' →
        Holed M sem ty (C a) (fun D => sumPost (Q D) (J D)) (fun _ => ∅) D' p') →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Holed M sem ty (fun r => Tree.dagger (fun a => C a r) a) Q (fun _ => ∅) D p
  /-- weaker postconditions -/
  | conseq {X : Type u} [Nominal 𝔸 X] {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
      {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
      {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X} :
      Holed M sem ty Φ Q Sp D p → (∀ D, Q D ⊆ Q' D) → (∀ D, Sp D ⊆ Sp' D) →
      Holed M sem ty Φ Q' Sp' D p

end Pool

end SSA

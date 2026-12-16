module

public import Silmaril.SSA.ThreadLaws.ChildStops.Defs
import Silmaril.Proofs.SSA.ThreadLaws.ChildStops.Paths

/-! Neel Krishnaswami, *SSA v2*, `lean/SSA/Thread/ChildStops.lean` at
`d313f96b7fd926454ca15d676f23000fc438d9ce`. Adapted to the pinned types.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA

namespace Tree

section Gen

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

/-- The labelling of a node, below the root. -/
theorem val_node_cons (a : Act) (κ : R a → Tree R X) (r : R a) (p : Path R) :
    (node a κ).val (⟨a, r⟩ :: p) = (κ r).val p :=
  proof_val_node_cons a κ r p

/-- The labelling of a node, below another action. -/
theorem val_node_cons_ne {a : Act} (κ : R a → Tree R X) {s : Σ a, R a} (h : s.1 ≠ a)
    (p : Path R) : (node a κ).val (s :: p) = Part.none :=
  proof_val_node_cons_ne κ h p

/-- **Sequencing after a tree with no leaf `ret` does nothing.** -/
theorem NoRet.bind_eq {c : Tree R X} (h : NoRet c) (k k' : X → Tree R Y) : bind c k = bind c k' :=
  NoRet.proof_bind_eq h k k'

theorem noRet_bot : NoRet (⊥ : Tree R X) :=
  proof_noRet_bot

theorem NoRet.ne_ret {c : Tree R X} (h : NoRet c) (x : X) : c ≠ ret x :=
  NoRet.proof_ne_ret h x

theorem NoRet.sub {a : Act} {κ : R a → Tree R X} (h : NoRet (node a κ)) (r : R a) :
    NoRet (κ r) :=
  NoRet.proof_sub h r

/-- **A property that no leaf has, and that the subtrees of a node keep, is of trees with no
leaf.** -/
theorem NoRet.coind (P : Tree R X → Prop)
    (hP : ∀ c, P c → (∀ x, c ≠ ret x) ∧ ∀ a (κ : R a → Tree R X), c = node a κ → ∀ r, P (κ r))
    {c : Tree R X} (h : P c) : NoRet c :=
  NoRet.proof_coind P hP h

theorem noRet_node {a : Act} {κ : R a → Tree R X} (h : ∀ r, NoRet (κ r)) : NoRet (node a κ) :=
  proof_noRet_node h

/-- Sequencing after a tree with no leaf has no leaf. -/
theorem NoRet.bind_left {c : Tree R X} (h : NoRet c) (k : X → Tree R Y) : NoRet (bind c k) :=
  NoRet.proof_bind_left h k

/-- Sequencing with trees with no leaf has no leaf. -/
theorem noRet_bind (c : Tree R X) {k : X → Tree R Y} (hk : ∀ x, NoRet (k x)) :
    NoRet (bind c k) :=
  proof_noRet_bind c hk

variable {B : (Σ a, R a) → Prop}

/-- The subtrees of a node. -/
theorem Stops.sub {a : Act} {κ : R a → Tree R X} (h : Stops B (node a κ)) (r : R a) :
    Stops B (κ r) :=
  Stops.proof_sub h r

/-- The subtree below an edge in `B` has no leaf. -/
theorem Stops.noRet {a : Act} {κ : R a → Tree R X} (h : Stops B (node a κ)) {r : R a}
    (hB : B ⟨a, r⟩) : NoRet (κ r) :=
  Stops.proof_noRet h hB

/-- **A property that the subtrees of a node keep, but for those below an edge in `B`, which
have no leaf, is of trees with no leaf below an edge in `B`.** -/
theorem Stops.coind (P : Tree R X → Prop)
    (hP : ∀ c, P c → ∀ a (κ : R a → Tree R X), c = node a κ →
      ∀ r, (B ⟨a, r⟩ → NoRet (κ r)) ∧ (¬ B ⟨a, r⟩ → P (κ r)))
    {c : Tree R X} (h : P c) : Stops B c :=
  Stops.proof_coind P hP h

/-- What `Stops.coind` asks, of a tree that has the property. -/
theorem Stops.destr {c : Tree R X} (h : Stops B c) {P : Tree R X → Prop} (hP : ∀ c, Stops B c → P c)
    (a : Act) (κ : R a → Tree R X) (e : c = node a κ) (r : R a) :
    (B ⟨a, r⟩ → NoRet (κ r)) ∧ (¬ B ⟨a, r⟩ → P (κ r)) :=
  Stops.proof_destr h hP a κ e r

theorem stops_ret (x : X) : Stops B (ret x : Tree R X) :=
  proof_stops_ret x

theorem stops_bot : Stops B (⊥ : Tree R X) :=
  proof_stops_bot

/-- A node: the subtrees below an edge in `B` have no leaf, and the others have the property. -/
theorem stops_node {a : Act} {κ : R a → Tree R X}
    (h : ∀ r, (B ⟨a, r⟩ → NoRet (κ r)) ∧ (¬ B ⟨a, r⟩ → Stops B (κ r))) : Stops B (node a κ) :=
  proof_stops_node h

/-- **Sequencing keeps the property.** -/
theorem Stops.bind {c : Tree R X} (h : Stops B c) {k : X → Tree R Y} (hk : ∀ x, Stops B (k x)) :
    Stops B (Tree.bind c k) :=
  Stops.proof_bind h hk

/-- **The loop keeps the property.** -/
theorem stops_dagger {f : X → Tree R (Y ⊕ X)} (hf : ∀ x, Stops B (f x)) (x : X) :
    Stops B (dagger f x) :=
  proof_stops_dagger hf x

end Gen

variable {𝔸 : Type u} {Fml : Type u} {S : ActSig.{u}} {X Y : Type u}

/-- The subtrees of a node. -/
theorem ChildStops.sub {a : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X} (h : ChildStops (node a κ))
    (r : (thrSigF 𝔸 Fml S).R a) : ChildStops (κ r) :=
  ChildStops.proof_sub h r

/-- The child of a `fork` has no leaf `ret`. -/
theorem ChildStops.child {P Q : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (h : ChildStops (node ⟨.inr .fork, (P, Q)⟩ κ)) : NoRet (κ (Sum.inr PUnit.unit)) :=
  ChildStops.proof_child h

theorem childStops_ret (x : X) : ChildStops (ret x : Tree (thrSigF 𝔸 Fml S).R X) :=
  proof_childStops_ret x

theorem ChildStops.bind {c : Tree (thrSigF 𝔸 Fml S).R X} (h : ChildStops c)
    {k : X → Tree (thrSigF 𝔸 Fml S).R Y} (hk : ∀ x, ChildStops (k x)) :
    ChildStops (Tree.bind c k) :=
  ChildStops.proof_bind h hk

theorem childStops_dagger {f : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}
    (hf : ∀ x, ChildStops (f x)) (x : X) : ChildStops (dagger f x) :=
  proof_childStops_dagger hf x

/-- **A `fork` whose child has no leaf `ret`.** -/
theorem childStops_fork {P Q : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (h1 : ∀ a : 𝔸, ChildStops (κ (Sum.inl a))) (h2 : NoRet (κ (Sum.inr PUnit.unit))) :
    ChildStops (node ⟨.inr .fork, (P, Q)⟩ κ) :=
  proof_childStops_fork h1 h2

/-- A node that is not a `fork`. -/
theorem childStops_node {a : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
    (ha : a.kind ≠ Sum.inr ThrKind.fork) (h : ∀ r, ChildStops (κ r)) : ChildStops (node a κ) :=
  proof_childStops_node ha h

/-- **A tree of the model**, which has no node of a thread. -/
theorem childStops_thrF (c : Tree S.R X) :
    ChildStops (thrF c : Tree (thrSigF 𝔸 Fml S).R X) :=
  proof_childStops_thrF c

end Tree

end SSA

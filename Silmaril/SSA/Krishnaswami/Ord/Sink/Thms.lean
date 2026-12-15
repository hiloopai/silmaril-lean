module

public import Silmaril.SSA.Krishnaswami.Ord.Sink.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ord.Sink

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Sink.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Ord

variable {B X Y : Type}

namespace Flow

variable (F : Flow B X Y)

variable {F}

/-! ## Trees and paths -/

/-- An ancestor of a node is the node or lies above a child of the ancestor that is itself an
ancestor of the node. -/
theorem Anc.eq_or_child {D : B → Option B} {a p : Option B} (h : Anc D a p) :
    a = p ∨ ∃ b, D b = a ∧ Anc D (some b) p :=
  Anc.proof_eq_or_child h

/-- A path from `main` to `x` followed by a path from `x` to `n` is a path from `main` to `n`,
which visits only nodes of the two paths. -/
theorem Path.append {x n : Option B} {l₁ l₂ : List (Option B)} (h₁ : F.Path none x l₁)
    (h₂ : F.Path x n l₂) : ∃ l, F.Path none n l ∧ ∀ y ∈ l, y ∈ l₁ ∨ y ∈ l₂ :=
  Path.proof_append h₁ h₂

/-- A subtree of a derivation is entered only through its root: a reachable node below `x` is
reached from `x` by a path that stays below `x`.  (The path is the part, after its last visit to
`x`, of a path from `main`.) -/
theorem IsDer.path_below {D : B → Option B} (hD : F.IsDer D) {n : Option B}
    {l : List (Option B)} (hl : F.Path none n l) :
    ∀ {x : Option B}, Anc D x n → ∃ l', F.Path x n l' ∧ ∀ y ∈ l', Anc D x y :=
  @IsDer.proof_path_below B X Y F D hD n l hl

/-- In a derivation, a dominator of a reachable node below `x` dominates `x` or is below `x`. -/
theorem IsDer.dom_or_anc {D : B → Option B} (hD : F.IsDer D) {x n q : Option B}
    (hn : F.Reach n) (hx : Anc D x n) (hq : F.Dom q n) : F.Dom q x ∨ Anc D x q :=
  IsDer.proof_dom_or_anc hD hn hx hq

/-! ## The ancestors after a sink step -/

section IsSink

variable {D D' : B → Option B} {a : Option B} {b : B} {C : Set B}

/-- The old parent of a block is an ancestor of its new parent. -/
theorem IsSink.anc_par (h : F.IsSink D D' a b C) (m : B) : Anc D' (D m) (D' m) :=
  IsSink.proof_anc_par h m

/-- A sink step keeps the ancestors of every node. -/
theorem IsSink.anc (h : F.IsSink D D' a b C) {x n : Option B} (hx : Anc D x n) : Anc D' x n :=
  IsSink.proof_anc h hx

/-- A sink step keeps the strict ancestors of every node. -/
theorem IsSink.sanc (h : F.IsSink D D' a b C) {x n : Option B} (hx : SAnc D x n) :
    SAnc D' x n :=
  IsSink.proof_sanc h hx

/-- After a sink step, `b` is a strict ancestor of the blocks that were moved. -/
theorem IsSink.sanc_new (h : F.IsSink D D' a b C) {c : B} (hc : c ∈ C) :
    SAnc D' (some b) (some c) :=
  IsSink.proof_sanc_new h hc

/-- Before a sink step of a tree, `b` is not a strict ancestor of the blocks that are moved. -/
theorem IsSink.not_sanc (h : F.IsSink D D' a b C) (hroot : Rooted D) {c : B} (hc : c ∈ C) :
    ¬ SAnc D (some b) (some c) :=
  IsSink.proof_not_sanc h hroot hc

/-- The ancestors after a sink step: those before it, and `b` for the nodes below a block that was
moved. -/
theorem IsSink.anc_iff (h : F.IsSink D D' a b C) {x n : Option B} :
    Anc D' x n ↔ Anc D x n ∨ (x = some b ∧ ∃ c ∈ C, Anc D (some c) n) :=
  IsSink.proof_anc_iff h

/-- A sink step takes derivations to derivations. -/
theorem IsSink.isDer (h : F.IsSink D D' a b C) (hD : F.IsDer D) : F.IsDer D' :=
  IsSink.proof_isDer h hD

/-- A sink step takes derivations to derivations. -/
theorem Sink.isDer (h : F.Sink D D') (hD : F.IsDer D) : F.IsDer D' :=
  let ⟨_, _, _, hs⟩ := h
  hs.isDer hD

/-- A sink step keeps the ancestors of every node. -/
theorem Sink.anc (h : F.Sink D D') {x n : Option B} (hx : Anc D x n) : Anc D' x n :=
  let ⟨_, _, _, hs⟩ := h
  hs.anc hx

/-- A sink step keeps the strict ancestors of every node. -/
theorem Sink.sanc (h : F.Sink D D') {x n : Option B} (hx : SAnc D x n) : SAnc D' x n :=
  let ⟨_, _, _, hs⟩ := h
  hs.sanc hx

end IsSink

/-! ## Every derivation sinks to the dominator tree -/

/-- Suppose every block is reachable.  A derivation that is not the dominator tree has a sink
step.

Some block `c₀` has a parent `a` that is not its immediate dominator `t`.  Then `t` is strictly
below `a` (`IsDer.dom_or_anc`), so below a child `b` of `a`, and `b` strictly dominates `c₀`.  The
step moves under `b` the children of `a` that `b` strictly dominates. -/
theorem IsDer.exists_sink {D T : B → Option B} (hreach : ∀ b, F.Reach (some b))
    (hD : F.IsDer D) (hT : ∀ b, F.IsIdom (T b) b) (hne : D ≠ T) : ∃ D', F.Sink D D' :=
  IsDer.proof_exists_sink hreach hD hT hne

/-- Suppose every block is reachable.  Every derivation reaches the dominator tree by sink steps.

Each step adds a pair to the strict ancestry of the tree and removes none. -/
theorem IsDer.sink_domTree [Finite B] {D T : B → Option B} (hreach : ∀ b, F.Reach (some b))
    (hD : F.IsDer D) (hT : ∀ b, F.IsIdom (T b) b) : Relation.ReflTransGen F.Sink D T :=
  IsDer.proof_sink_domTree hreach hD hT

end Flow

end SSA.Ord

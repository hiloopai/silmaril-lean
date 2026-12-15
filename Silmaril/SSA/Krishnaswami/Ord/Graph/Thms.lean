module

public import Silmaril.SSA.Krishnaswami.Ord.Graph.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ord.Graph

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Graph.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Ord

variable {B X Y : Type}

namespace Flow

variable (F : Flow B X Y)

variable {F}

/-- A node that a path visits before its end is the end of a shorter path, which visits only
nodes that the path visits before its end. -/
theorem Path.pre {a n p : Option B} {l : List (Option B)} (h : F.Path a n l) (hp : p ∈ l.tail) :
    ∃ l', F.Path a p l' ∧ l'.length < l.length ∧ ∀ x ∈ l', x ∈ l.tail :=
  Path.proof_pre h hp

/-- A node on a path, other than its end, is visited before the end. -/
theorem Path.mem_tail {a n p : Option B} {l : List (Option B)} (h : F.Path a n l) (hp : p ∈ l)
    (hne : p ≠ n) : p ∈ l.tail :=
  Path.proof_mem_tail h hp hne

/-- Every node on a path from `main` is reachable. -/
theorem Path.reach_of_mem {n p : Option B} {l : List (Option B)} (h : F.Path none n l)
    (hp : p ∈ l) : F.Reach p :=
  Path.proof_reach_of_mem h hp

theorem reach_main : F.Reach none :=
  proof_reach_main

theorem Reach.edge {j : Option B} {i : B} (h : F.Reach j) (he : F.edge j i) : F.Reach (some i) :=
  let ⟨_, hl⟩ := h
  ⟨_, hl.snoc he⟩

/-- A reachable block is reached by a path that visits it only at its end. -/
theorem Reach.first {n : Option B} (h : F.Reach n) : ∃ l, F.Path none n l ∧ n ∉ l.tail :=
  Reach.proof_first h

theorem dom_refl (n : Option B) : F.Dom n n :=
  proof_dom_refl n

theorem dom_main (n : Option B) : F.Dom none n :=
  proof_dom_main n

theorem Dom.eq_main {p : Option B} (h : F.Dom p none) : p = none :=
  Dom.proof_eq_main h

theorem sdom_main (b : B) : F.SDom none (some b) :=
  proof_sdom_main b

theorem Dom.trans {p q r : Option B} (hpq : F.Dom p q) (hqr : F.Dom q r) : F.Dom p r :=
  Dom.proof_trans hpq hqr

/-- A strict dominator of the end of a path is the end of a shorter path. -/
theorem SDom.shorter {p n : Option B} (h : F.SDom p n) {l : List (Option B)}
    (hl : F.Path none n l) : ∃ l', F.Path none p l' ∧ l'.length < l.length :=
  SDom.proof_shorter h hl

theorem SDom.dom_trans {p q r : Option B} (hpq : F.SDom p q) (hqr : F.Dom q r)
    (hr : F.Reach r) : F.SDom p r :=
  SDom.proof_dom_trans hpq hqr hr

/-- The dominators of a reachable block are totally ordered by dominance. -/
theorem dom_total {p q b : Option B} (hb : F.Reach b) (hp : F.Dom p b) (hq : F.Dom q b) :
    F.Dom p q ∨ F.Dom q p :=
  proof_dom_total hb hp hq

section Tree

variable (par : B → Option B)

variable {par}

theorem Anc.trans {a m n : Option B} (h₁ : Anc par a m) (h₂ : Anc par m n) : Anc par a n :=
  Anc.proof_trans h₁ h₂

theorem Anc.eq_or_sanc {a n : Option B} (h : Anc par a n) : a = n ∨ SAnc par a n :=
  Anc.proof_eq_or_sanc h

theorem Anc.eq_main {a : Option B} (h : Anc par a none) : a = none :=
  Anc.proof_eq_main h

theorem SAnc.anc {a n : Option B} (h : SAnc par a n) : Anc par a n :=
  SAnc.proof_anc h

theorem Anc.sanc_of_ne {a n : Option B} (h : Anc par a n) (hne : a ≠ n) : SAnc par a n :=
  h.eq_or_sanc.resolve_left hne

theorem SAnc.trans_anc {a m n : Option B} (h₁ : SAnc par a m) (h₂ : Anc par m n) :
    SAnc par a n := by
  induction h₂ with
  | refl => exact h₁
  | step _ ih => exact ih.anc

theorem Anc.trans_sanc {a m n : Option B} (h₁ : Anc par a m) (h₂ : SAnc par m n) :
    SAnc par a n :=
  Anc.proof_trans_sanc h₁ h₂

theorem SAnc.trans {a m n : Option B} (h₁ : SAnc par a m) (h₂ : SAnc par m n) : SAnc par a n :=
  SAnc.proof_trans h₁ h₂

theorem sanc_par (b : B) : SAnc par (par b) (some b) :=
  proof_sanc_par b

theorem Rooted.anc_main (h : Rooted par) (n : Option B) : Anc par none n :=
  Rooted.proof_anc_main h n

/-- In a tree, strict ancestry is irreflexive. -/
theorem Rooted.sanc_irrefl (h : Rooted par) (n : Option B) : ¬ SAnc par n n :=
  Rooted.proof_sanc_irrefl h n

theorem Rooted.sanc_ne (h : Rooted par) {a n : Option B} (ha : SAnc par a n) : a ≠ n :=
  Rooted.proof_sanc_ne h ha

end Tree

section Dom

variable (F) (par : B → Option B)

variable {F par}

/-- Weakening for `Σ | Γ; K ⊢ D`. -/
theorem Scoped.mono {n : Option B} {Γ Γ' : Set X} {K K' : Set Y} (h : F.Scoped par n Γ K)
    (hΓ : Γ ⊆ Γ') (hK : K ⊆ K') : F.Scoped par n Γ' K' :=
  Scoped.proof_mono h hΓ hK

/-- The jump premise, for the control-flow graph: the parent of the target of an edge is an
ancestor of its source. -/
theorem IsDer.edge (h : F.IsDer par) {j : Option B} {i : B} (he : F.edge j i) :
    Anc par (par i) j :=
  IsDer.proof_edge h he

/-- The instance of dom at each block of a derivation has scope within `scope_D` and labels
within `K'_D` (§3.5, "by induction on the depth"). -/
theorem Derives.isDer (h : F.Derives par) : F.IsDer par :=
  Derives.proof_isDer h

/-- Conversely, a tree whose blocks satisfy the two premises for `scope_D` and `K'_D` is a
derivation by the rule dom.  The program is finite. -/
theorem IsDer.derives [Finite B] (h : F.IsDer par) : F.Derives par :=
  IsDer.proof_derives h

/-- §3.5: a derivation by the rule dom is a tree in which every block satisfies the scope premise
for `scope_D` and the jump premise for `K'_D`. -/
theorem derives_iff [Finite B] : F.Derives par ↔ F.IsDer par :=
  ⟨Derives.isDer, IsDer.derives⟩

/-! ## (D1) Soundness -/

/-- (D1): every path from `main` to a block passes through every ancestor of that block in `D`. -/
theorem IsDer.anc_mem_path (h : F.IsDer par) {n : Option B} {l : List (Option B)}
    (hl : F.Path none n l) : ∀ {a : Option B}, Anc par a n → a ∈ l :=
  @IsDer.proof_anc_mem_path B X Y F par h n l hl

/-- (D1): ancestors in `D` are dominators. -/
theorem IsDer.anc_dom (h : F.IsDer par) {a n : Option B} (ha : Anc par a n) : F.Dom a n :=
  IsDer.proof_anc_dom h ha

/-- (D1): strict ancestors in `D` are strict dominators. -/
theorem IsDer.sanc_sdom (h : F.IsDer par) {a n : Option B} (ha : SAnc par a n) : F.SDom a n :=
  IsDer.proof_sanc_sdom h ha

/-- (D1): every variable a block uses is in `Γ` or is bound by a block that strictly dominates
it. -/
theorem IsDer.use_sdom (h : F.IsDer par) {n : Option B} {x : X} (hx : x ∈ F.use n) :
    x ∈ F.inp ∨ ∃ p, F.SDom p n ∧ x ∈ F.bound p :=
  IsDer.proof_use_sdom h hx

/-- An ancestor of a reachable block is reachable. -/
theorem IsDer.reach_anc (h : F.IsDer par) {a n : Option B} (ha : Anc par a n) (hn : F.Reach n) :
    F.Reach a :=
  let ⟨_, hl⟩ := hn
  hl.reach_of_mem (h.anc_mem_path hl ha)

/-- A reachable block has an immediate dominator ("this is defined because every block is
reachable and `main` is not a jump target"). -/
theorem exists_idom [Finite B] {b : B} (hb : F.Reach (some b)) : ∃ p, F.IsIdom p b :=
  proof_exists_idom hb

/-- An immediate dominator is unique. -/
theorem IsIdom.unique {p q : Option B} {b : B} (hb : F.Reach (some b)) (hp : F.IsIdom p b)
    (hq : F.IsIdom q b) : p = q := by
  by_contra hne
  exact (SDom.dom_trans ⟨hq.2 p hp.1, hne⟩ (hp.2 q hq.1)
    (let ⟨_, hl⟩ := hb; hl.reach_of_mem (hp.1.1 _ hl))).2 rfl

/-- A parent function that sends each block to a strict dominator describes a tree, when every
block is reachable: following parents ends at `main`. -/
theorem rooted_of_sdom {T : B → Option B} (hreach : ∀ b, F.Reach (some b))
    (hT : ∀ b, F.SDom (T b) (some b)) : Rooted T :=
  proof_rooted_of_sdom hreach hT

/-- In the dominator tree, every strict dominator of a reachable block is a strict ancestor. -/
theorem sanc_of_sdom {T : B → Option B} (hT : ∀ b, F.IsIdom (T b) b) {d n : Option B}
    (hn : F.Reach n) (hd : F.SDom d n) : SAnc T d n :=
  proof_sanc_of_sdom hT hn hd

/-- (D2) The dominator tree is the best derivation.  Suppose every block is reachable.  If some
`D` is a derivation, then so is the dominator tree `T`, the tree in which the parent of a block is
its immediate dominator. -/
theorem IsDer.domTree {D T : B → Option B} (hreach : ∀ b, F.Reach (some b)) (hD : F.IsDer D)
    (hT : ∀ b, F.IsIdom (T b) b) : F.IsDer T :=
  IsDer.proof_domTree hreach hD hT

/-- The dominator tree exists when every block is reachable. -/
theorem exists_domTree [Finite B] (hreach : ∀ b, F.Reach (some b)) :
    ∃ T : B → Option B, ∀ b, F.IsIdom (T b) b :=
  ⟨fun b => (exists_idom (hreach b)).choose, fun b => (exists_idom (hreach b)).choose_spec⟩

/-- (D2), existence: if every block is reachable and there is a derivation, there is one whose
tree is the dominator tree. -/
theorem IsDer.exists_domTree [Finite B] {D : B → Option B} (hreach : ∀ b, F.Reach (some b))
    (hD : F.IsDer D) : ∃ T : B → Option B, (∀ b, F.IsIdom (T b) b) ∧ F.IsDer T :=
  let ⟨T, hT⟩ := Flow.exists_domTree hreach
  ⟨T, hT, hD.domTree hreach hT⟩

/-- In a tree whose parent function sends each block to a strict dominator, every strict
ancestor of a reachable block strictly dominates it. -/
theorem sdom_of_sanc {T : B → Option B} (hT : ∀ b, F.SDom (T b) (some b)) {a : Option B} {b : B}
    (hb : F.Reach (some b)) (h : SAnc T a (some b)) : F.SDom a (some b) :=
  proof_sdom_of_sanc hT hb h

/-- (D2): the strict ancestors of a block in the dominator tree are its strict dominators. -/
theorem sanc_domTree_iff {T : B → Option B} (hreach : ∀ b, F.Reach (some b))
    (hT : ∀ b, F.IsIdom (T b) b) {a : Option B} {b : B} :
    SAnc T a (some b) ↔ F.SDom a (some b) :=
  ⟨sdom_of_sanc (fun b => (hT b).1) (hreach b), sanc_of_sdom hT (hreach b)⟩

end Dom

section Comap

variable {B' : Type}

variable {ι : B' → B} {hι : Function.Injective ι}

/-- A path of the smaller program is a path of the larger. -/
theorem Path.of_comap {a n : Option B'} {l : List (Option B')} (h : (F.comap ι hι).Path a n l) :
    F.Path (a.map ι) (n.map ι) (l.map (Option.map ι)) := by
  induction h with
  | nil => exact .nil _
  | snoc _ he ih => exact ih.snoc he

theorem Reach.of_comap {n : Option B'} (h : (F.comap ι hι).Reach n) : F.Reach (n.map ι) :=
  let ⟨_, hl⟩ := h
  ⟨_, hl.of_comap⟩

/-- When `B'` contains the reachable blocks, a path from `main` is a path of the smaller
program. -/
theorem Path.comap (hrange : ∀ b, F.Reach (some b) → ∃ b', ι b' = b) {n : Option B}
    {l : List (Option B)} (h : F.Path none n l) :
    ∃ n' l', (F.comap ι hι).Path none n' l' ∧ n'.map ι = n :=
  Path.proof_comap hrange h

/-- When `B'` is the set of reachable blocks, every block of the smaller program is reachable. -/
theorem reach_comap (hrange : ∀ b, F.Reach (some b) ↔ ∃ b', ι b' = b) (b' : B') :
    (F.comap ι hι).Reach (some b') :=
  proof_reach_comap hrange b'

end Comap

end Flow

end SSA.Ord

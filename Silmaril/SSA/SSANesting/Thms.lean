module

public import Silmaril.SSA.SSANesting.Defs
import Silmaril.Proofs.SSA.SSANesting.Graph
import Silmaril.Proofs.SSA.SSANesting.Restriction

/-! Neel Krishnaswami’s ordinary SSA nesting theorems (P), (N-dom) and (N1)–(N4). -/

public section

namespace SSA.Ord.Flow

variable {B X Y : Type} {F : Flow B X Y} {D : B → Option B}
  {p q n : Option B} {b : B} {l : List (Option B)}

/-- FV satisfies the backwards dataflow equation. -/
theorem live_fixed (F : Flow B X Y) : F.transfer F.live = F.live :=
  Proofs.live_fixed F

/-- FV is the least pre-fixed point, including on cycles. -/
theorem live_least {V : Option B → Set X} (h : ∀ n, F.transfer V n ⊆ V n) :
    ∀ n, F.live n ⊆ V n :=
  Proofs.live_least h

/-- Exactly the extra naming convention used for the scope premise of (N2). -/
theorem fresh_iff_use_live : F.UseFresh ↔ ∀ n, F.use n ⊆ F.live n :=
  Proofs.fresh_iff_use_live

/-- Nothing nests main if only inputs are live there. -/
theorem not_nests_main (h : F.live none ⊆ F.inp) : ¬ F.Nests p none :=
  Proofs.not_nests_main h

/-- (P) Propagate a nesting requirement backwards until reaching its binder. -/
theorem nests_edge (hn : F.Nests p (some b)) (he : F.edge q b) (hne : q ≠ p) :
    F.Nests p q :=
  Proofs.nests_edge hn he hne

/-- (P) Paths are stored end first. The endpoint itself may equal p. -/
theorem nests_path (hl : F.Path q n l) (hn : F.Nests p n) (hp : p ∉ l.tail) :
    F.Nests p q :=
  Proofs.nests_path hl hn hp

/-- (N-dom) The nester occurs before the end on every path from main. -/
theorem nests_mem_tail (h : F.live none ⊆ F.inp) (hn : F.Nests p n)
    (hl : F.Path none n l) : p ∈ l.tail :=
  Proofs.nests_mem_tail h hn hl

/-- (N-dom) Strict dominance needs reachability, but no acyclicity hypothesis. -/
theorem nests_sdom (h : F.live none ⊆ F.inp) (hr : F.Reach n) (hn : F.Nests p n) :
    F.SDom p n :=
  Proofs.nests_sdom h hr hn

/-- A reachable block cannot depend on a binding in an unreachable block. -/
theorem reach_nester (h : F.live none ⊆ F.inp) (hr : F.Reach n) (hn : F.Nests p n) :
    F.Reach p :=
  Proofs.reach_nester h hr hn

/-- (N1) Lexical scope contains all names live on entry. -/
theorem live_scope (h : F.IsDer D) : ∀ n, F.live n ⊆ F.scope D n :=
  Proofs.live_scope h

/-- (N1) Every nester is a strict ancestor in every derivation. -/
theorem nests_sanc (h : F.IsDer D) (hn : F.Nests p n) : SAnc D p n :=
  Proofs.nests_sanc h hn

/-- (N1) A derivation enforces local freshness as well as (N), even for dead blocks. -/
theorem nesting_of_isDer (h : F.IsDer D) : F.UseFresh ∧ F.Nesting :=
  Proofs.nesting_of_isDer h

/-- (N2) Walk backwards to the first of the two nesters, allowing repeated nodes. -/
theorem nests_total (h : F.live none ⊆ F.inp) (hr : F.Reach n)
    (hp : F.Nests p n) (hq : F.Nests q n) (hne : p ≠ q) :
    F.Nests p q ∨ F.Nests q p :=
  Proofs.nests_total h hr hp hq hne

/-- (N2) The last nester encountered on any entry path is the closest. -/
theorem exists_nestParent (hr : F.Reach (some b)) : ∃ p, F.IsNestParent p b :=
  Proofs.exists_nestParent hr

/-- The closest nester (or main) is independent of the path. -/
theorem nestParent_unique (h : F.live none ⊆ F.inp) (hr : F.Reach (some b))
    (hp : F.IsNestParent p b) (hq : F.IsNestParent q b) : p = q :=
  Proofs.nestParent_unique h hr hp hq

theorem nestingTree_parent (hr : F.Reach (some b)) : F.IsNestParent (F.nestingTree b) b :=
  Proofs.nestingTree_parent hr

/-- (N2) Following closest nesters ends at main. -/
theorem nestingTree_rooted (h : F.live none ⊆ F.inp) (hr : ∀ b, F.Reach (some b)) :
    Rooted F.nestingTree :=
  Proofs.nestingTree_rooted h hr

/-- (N2) Exact ancestry, including the root exception for a nester-free block. -/
theorem sanc_nestingTree_iff (h : F.live none ⊆ F.inp) (hr : ∀ b, F.Reach (some b)) :
    SAnc F.nestingTree p (some b) ↔ p = none ∨ F.Nests p (some b) :=
  Proofs.sanc_nestingTree_iff h hr

/-- (N2) Check both premises of dom for the canonical parent function. -/
theorem nestingTree_isDer (hf : F.UseFresh) (h : F.Nesting) (hr : ∀ b, F.Reach (some b)) :
    F.IsDer F.nestingTree :=
  Proofs.nestingTree_isDer hf h hr

/-- (N3) For reachable programs, resolution and entry liveness suffice for (N). -/
theorem nesting_iff (hr : ∀ b, F.Reach (some b)) :
    F.Nesting ↔ F.live none ⊆ F.inp ∧ F.Consistent :=
  Proofs.nesting_iff hr

/-- (N4) Both bounds apply to every derivation, even on unreachable blocks. -/
theorem ancestry_bounds (h : F.IsDer D) :
    ((p = none ∨ F.Nests p (some b)) → SAnc D p (some b)) ∧
      (SAnc D p (some b) → F.SDom p (some b)) :=
  Proofs.ancestry_bounds h

/-- (N4) The least and greatest trees both realize dom, with the claimed exact bounds. -/
theorem canonical_derivations [Finite B] (hf : F.UseFresh) (h : F.Nesting)
    (hr : ∀ b, F.Reach (some b)) :
    F.Derives F.nestingTree ∧
      (∀ p b, SAnc F.nestingTree p (some b) ↔ p = none ∨ F.Nests p (some b)) ∧
      ∃ T, F.Derives T ∧ (∀ b, F.IsIdom (T b) b) ∧
        ∀ p b, SAnc T p (some b) ↔ F.SDom p (some b) :=
  Proofs.canonical_derivations hf h hr

/-- (N1)–(N3) An external interface admits a derivation exactly under these checks. -/
theorem derives_iff_nesting [Finite B] (hr : ∀ b, F.Reach (some b)) :
    (∃ D, F.Derives D) ↔ F.UseFresh ∧ F.Nesting :=
  Proofs.derives_iff_nesting hr

/-- (N3) Equivalence with the variable-scope test for strict SSA. On a dead use site
dominance uses the ordinary universal quantification over an empty set of paths. -/
theorem live_iff_use_sdom (hc : F.Consistent) :
    (F.UseFresh ∧ F.live none ⊆ F.inp) ↔
      ∀ n x, x ∈ F.use n → x ∈ F.inp ∨ ∃ p, F.SDom p n ∧ x ∈ F.bound p :=
  Proofs.live_iff_use_sdom hc

/-- The flat sibling tree works exactly when no labelled block needs to enclose
another. Main can still provide bindings. This result includes dead blocks. -/
theorem flat_derives_iff [Finite B] :
    F.Derives (fun _ => none) ↔
      F.UseFresh ∧ F.Nesting ∧ ∀ b n, ¬ F.Nests (some b) n :=
  Proofs.flat_derives_iff

/-! ## Restriction to the reachable labels -/

variable {B' : Type} {ι : B' → B} {hι : Function.Injective ι}

/-- (N2′) Removing unreachable blocks preserves every live-in set of the survivors. -/
theorem live_comap (hr : ∀ b, F.Reach (some b) ↔ ∃ i, ι i = b) (n : Option B') :
    (F.comap ι hι).live n = F.live (n.map ι) :=
  Proofs.live_comap hr n

/-- (N2′) Nesting is preserved in both directions, even through intermediate binders. -/
theorem nests_comap_iff (hr : ∀ b, F.Reach (some b) ↔ ∃ i, ι i = b)
    (h : F.live none ⊆ F.inp) (p n : Option B') :
    (F.comap ι hι).Nests p n ↔ F.Nests (p.map ι) (n.map ι) :=
  Proofs.nests_comap_iff hr h p n

/-- (N2′) Pruning commutes with selecting the parent of a reachable block. -/
theorem nestingTree_comap (hr : ∀ b, F.Reach (some b) ↔ ∃ i, ι i = b)
    (h : F.live none ⊆ F.inp) (b : B') :
    ((F.comap ι hι).nestingTree b).map ι = F.nestingTree (ι b) :=
  Proofs.nestingTree_comap hr h b

/-- (N2′) Even cycles of nesting among discarded blocks are harmless. -/
theorem nesting_comap (hr : ∀ b, F.Reach (some b) ↔ ∃ i, ι i = b)
    (hf : F.UseFresh) (h : F.live none ⊆ F.inp) (hc : F.Consistent) :
    (F.comap ι hι).UseFresh ∧ (F.comap ι hι).Nesting :=
  Proofs.nesting_comap hr hf h hc

/-- (N2′) Condition (N) and a derivation on precisely the reachable part. -/
theorem reachableFlow_derives [Finite B] (hf : F.UseFresh) (h : F.Nesting) :
    F.reachableFlow.Nesting ∧ F.reachableFlow.Derives F.reachableFlow.nestingTree :=
  Proofs.reachableFlow_derives hf h

end SSA.Ord.Flow

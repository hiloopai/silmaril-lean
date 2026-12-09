module

public import Silmaril.Jitawa.Heap.Defs
public import Silmaril.Containers.Cas.Thms
import Silmaril.Proofs.Jitawa.Heap.Arena
import Silmaril.Proofs.Jitawa.Heap.Gc
import Silmaril.Proofs.Jitawa.Heap.Diff
import Silmaril.Proofs.Jitawa.Heap.Foreign
import Silmaril.Proofs.Jitawa.Heap.Authority

/-!
# Jitawa heaps: theorems

PROVED (standard axioms). Proofs longer than a few lines are in
`Silmaril.Proofs.Jitawa.Heap` and only pointed at from here.

**Dense syntax arenas.**

* `zero_one_bijection`, `oneBased_fits32`: 0-based and 1-based identifiers correspond, and the
  1-based identifiers of an arena with `Fits32` still fit in 32 bits;
* `decode_total_of_wf`: every node of a well-formed arena decodes;
* `decode_injective_of_canonical`: in a hash-consed arena, an S-expression has one node;
* `intern_preserves_wf`, `intern_preserves_canonical`, `intern_preserves_existing`,
  `intern_sound`: interning keeps well-formedness, hash-consing, every existing node and table
  entry and its denotation, and returns a node that decodes to the interned expression.

**Copying compaction and ordered maps.**

* `gcCompact_preserves_wf`: a compaction of a well-formed arena is well-formed;
* `gcCompact_preserves_denotation`, `gcCompact_roots_denote`: a forwarded node decodes exactly
  as its source, under any import resolver; in particular every root does;
* `gcCompact_preserves_sharing`: nodes shared in the source stay shared in the target, and no
  two source nodes are merged;
* `gcCompaction_id`: the specification is satisfiable (the identity compacts a well-formed
  arena from all of its nodes);
* `OrdMap.diff_spec`, `OrdMap.diff_eq_nil_iff`: on sorted maps the merge diff yields exactly
  the entries `OrdMap.entryAt` assigns to keys, and it is empty exactly when the maps agree.

**Foreign imports over a content-addressed store** (`Silmaril.Containers.Cas`).

* `decodeWith_congr_res`: decoding depends on the resolver only on the arena's imports;
* `foreign_decode_agree_of_sound`: two sound stores under a hash that binds on their contents
  decode identically when they hold the same digests of the import closure;
* `foreign_decode_replay_of_sound`: a witness store that holds the live store's part of the
  closure replays every successful decode.

**Certified epochs.**

* `checker_moves_only_by_certified_promotion`; `rejected_preserves_checker`,
  `missing_preserves_checker`, `corrupt_preserves_checker`, `gasExhausted_preserves_checker`;
* `level_skip_impossible`, `promotion_below_eleven`;
* `reach_level_requires_certified_chain`: reaching level `k` from level 1 takes `k - 1`
  certified promotions, one from each level in between;
* `witness_replay_soundness`: an accepted proof action is accepted again on any sound witness
  store holding its recorded dependency closure.
-/

public section

namespace Silmaril.Jitawa.Heap

open Silmaril.Containers.Cas

variable {D : Type}

/-! ## Dense syntax arenas -/

theorem zero_one_bijection :
    (∀ i, ofOneBased (toOneBased i) = some i) ∧
      (∀ j i, ofOneBased j = some i → toOneBased i = j) ∧ ofOneBased 0 = none :=
  Silmaril.Proofs.Jitawa.Heap.zero_one_bijection

theorem oneBased_fits32 {a : DenseArena D} (ha : a.Fits32) {i : NodeId}
    (hi : i < a.nodes.length) : i.Fits32 ∧ toOneBased i < 2 ^ 32 :=
  ⟨Nat.lt_trans hi ha, Nat.lt_of_le_of_lt hi ha⟩

theorem decode_total_of_wf {a : DenseArena D} (ha : a.WellFormed) {i : NodeId}
    (hi : i < a.nodes.length) : ∃ e, a.decode i = some e :=
  Silmaril.Proofs.Jitawa.Heap.decode_total_of_wf ha hi

theorem decode_injective_of_canonical {a : DenseArena D} (ha : a.Canonical) {e : SExp D}
    {i j : NodeId} (hi : a.decode i = some e) (hj : a.decode j = some e) : i = j :=
  Silmaril.Proofs.Jitawa.Heap.decode_injective_of_canonical ha hi hj

theorem intern_preserves_wf [DecidableEq D] {a : DenseArena D} (ha : a.WellFormed)
    (e : SExp D) : (a.intern e).1.WellFormed :=
  Silmaril.Proofs.Jitawa.Heap.intern_preserves_wf ha e

theorem intern_preserves_canonical [DecidableEq D] {a : DenseArena D} (ha : a.Canonical)
    (e : SExp D) : (a.intern e).1.Canonical :=
  Silmaril.Proofs.Jitawa.Heap.intern_preserves_canonical ha e

theorem intern_preserves_existing [DecidableEq D] (a : DenseArena D) (e : SExp D) :
    a.Extends (a.intern e).1 ∧
      (∀ i x, a.decode i = some x → (a.intern e).1.decode i = some x) :=
  Silmaril.Proofs.Jitawa.Heap.intern_preserves_existing a e

theorem intern_sound [DecidableEq D] {a : DenseArena D} (ha : a.WellFormed) (e : SExp D) :
    (a.intern e).2 < (a.intern e).1.nodes.length ∧
      (a.intern e).1.decode (a.intern e).2 = some e :=
  Silmaril.Proofs.Jitawa.Heap.intern_sound ha e

/-! ## Copying compaction -/

theorem gcCompact_preserves_wf {src dst : DenseArena D} {roots : List NodeId} {fwd : FwdMap}
    (hsrc : src.WellFormed) (hc : GcCompaction src dst roots fwd) : dst.WellFormed :=
  Silmaril.Proofs.Jitawa.Heap.gcCompact_preserves_wf hsrc hc

theorem gcCompact_preserves_denotation {src dst : DenseArena D} {roots : List NodeId}
    {fwd : FwdMap} (hsrc : src.WellFormed) (hc : GcCompaction src dst roots fwd)
    (res : D → Option (SExp D)) {i j : NodeId} (hij : fwd i = some j) :
    dst.decodeWith res j = src.decodeWith res i :=
  Silmaril.Proofs.Jitawa.Heap.gcCompact_preserves_denotation hsrc hc res hij

theorem gcCompact_roots_denote {src dst : DenseArena D} {roots : List NodeId} {fwd : FwdMap}
    (hsrc : src.WellFormed) (hc : GcCompaction src dst roots fwd) (res : D → Option (SExp D))
    {r : NodeId} (hr : r ∈ roots) :
    ∃ j, fwd r = some j ∧ dst.decodeWith res j = src.decodeWith res r :=
  Silmaril.Proofs.Jitawa.Heap.gcCompact_roots_denote hsrc hc res hr

theorem gcCompact_preserves_sharing {src dst : DenseArena D} {roots : List NodeId}
    {fwd : FwdMap} (hc : GcCompaction src dst roots fwd) :
    (∀ p q c p' q', src.Child p c → src.Child q c → fwd p = some p' → fwd q = some q' →
      ∃ c', fwd c = some c' ∧ dst.Child p' c' ∧ dst.Child q' c') ∧
    (∀ i i' j, fwd i = some j → fwd i' = some j → i = i') :=
  Silmaril.Proofs.Jitawa.Heap.gcCompact_preserves_sharing hc

theorem gcCompaction_id {a : DenseArena D} (ha : a.WellFormed) :
    GcCompaction a a (List.range a.nodes.length)
      (fun i => if i < a.nodes.length then some i else none) :=
  Silmaril.Proofs.Jitawa.Heap.gcCompaction_id ha

/-! ## Ordered maps -/

theorem OrdMap.diff_spec {V : Type} [DecidableEq V] {l r : OrdMap V} (hl : l.Sorted)
    (hr : r.Sorted) (e : DiffEntry V) :
    e ∈ OrdMap.diff l r ↔ ∃ k, OrdMap.entryAt k (l.lookup k) (r.lookup k) = some e :=
  Silmaril.Proofs.Jitawa.Heap.OrdMap.diff_spec hl hr e

theorem OrdMap.diff_eq_nil_iff {V : Type} [DecidableEq V] {l r : OrdMap V} (hl : l.Sorted)
    (hr : r.Sorted) : OrdMap.diff l r = [] ↔ ∀ k, l.lookup k = r.lookup k :=
  Silmaril.Proofs.Jitawa.Heap.OrdMap.diff_eq_nil_iff hl hr

/-! ## Foreign imports over a content-addressed store -/

theorem decodeWith_congr_res {res res' : D → Option (SExp D)} {a : DenseArena D}
    (h : ∀ d ∈ a.imports, res d = res' d) (i : NodeId) :
    a.decodeWith res i = a.decodeWith res' i :=
  Silmaril.Proofs.Jitawa.Heap.decodeWith_congr_res h i

theorem foreign_decode_agree_of_sound {h : DenseArena D → D} {S T : Store D (DenseArena D)}
    (hS : Store.Sound h S) (hT : Store.Sound h T)
    (hinj : Store.InjOn h (fun c => S.Holds c ∨ T.Holds c)) {fuel : Nat} {a : DenseArena D}
    (hW : ∀ d, ImportClosure S fuel a d → ((S d).isSome ↔ (T d).isSome)) (i : NodeId) :
    decodeForeign T fuel a i = decodeForeign S fuel a i :=
  Silmaril.Proofs.Jitawa.Heap.foreign_decode_agree_of_sound hS hT hinj hW i

theorem foreign_decode_replay_of_sound {h : DenseArena D → D} {S T : Store D (DenseArena D)}
    (hS : Store.Sound h S) (hT : Store.Sound h T)
    (hinj : Store.InjOn h (fun c => S.Holds c ∨ T.Holds c)) {fuel : Nat} {a : DenseArena D}
    (hW : ∀ d, ImportClosure S fuel a d → (S d).isSome → (T d).isSome) {i : NodeId}
    {e : SExp D} (hd : decodeForeign S fuel a i = some e) : decodeForeign T fuel a i = some e :=
  Silmaril.Proofs.Jitawa.Heap.foreign_decode_replay_of_sound hS hT hinj hW hd

/-! ## Certified epochs -/

theorem checker_moves_only_by_certified_promotion {s s' : AuthorityState D}
    {c : EpochPromotionClaim D} (h : AuthorityStep s c s') (hmove : s'.checker ≠ s.checker) :
    c.Certified ∧ c.source = s.checker ∧ s'.checker = c.target ∧ s'.world = c.checkpoint :=
  Silmaril.Proofs.Jitawa.Heap.checker_moves_only_by_certified_promotion h hmove

theorem rejected_preserves_checker {s s' : AuthorityState D} {c : EpochPromotionClaim D}
    (h : AuthorityStep s c s') (hout : c.outcome = .rejected) :
    s'.checker = s.checker ∧ s'.world = s.world :=
  Silmaril.Proofs.Jitawa.Heap.not_accepted_preserves_checker h (by rw [hout]; decide)

theorem missing_preserves_checker {s s' : AuthorityState D} {c : EpochPromotionClaim D}
    (h : AuthorityStep s c s') (hout : c.outcome = .missing) :
    s'.checker = s.checker ∧ s'.world = s.world :=
  Silmaril.Proofs.Jitawa.Heap.not_accepted_preserves_checker h (by rw [hout]; decide)

theorem corrupt_preserves_checker {s s' : AuthorityState D} {c : EpochPromotionClaim D}
    (h : AuthorityStep s c s') (hout : c.outcome = .corrupt) :
    s'.checker = s.checker ∧ s'.world = s.world :=
  Silmaril.Proofs.Jitawa.Heap.not_accepted_preserves_checker h (by rw [hout]; decide)

theorem gasExhausted_preserves_checker {s s' : AuthorityState D} {c : EpochPromotionClaim D}
    (h : AuthorityStep s c s') (hout : c.outcome = .gasExhausted) :
    s'.checker = s.checker ∧ s'.world = s.world :=
  Silmaril.Proofs.Jitawa.Heap.not_accepted_preserves_checker h (by rw [hout]; decide)

theorem level_skip_impossible {s s' : AuthorityState D} {c : EpochPromotionClaim D}
    (h : AuthorityStep s c s') :
    s.checker.level ≤ s'.checker.level ∧ s'.checker.level ≤ s.checker.level + 1 :=
  Silmaril.Proofs.Jitawa.Heap.level_skip_impossible h

/-- Level 11 is the last: no certified claim promotes from it. -/
theorem promotion_below_eleven {c : EpochPromotionClaim D} (hc : c.Certified) :
    c.source.level < 11 := by
  have := c.target.le_eleven; have := hc.2.1; omega

theorem reach_level_requires_certified_chain {s s' : AuthorityState D}
    {cs : List (EpochPromotionClaim D)} (h : AuthorityRun s cs s') (h1 : s.checker.level = 1)
    {k : Nat} (hk : s'.checker.level = k) :
    ∃ chain, chain.Sublist cs ∧ chain.length = k - 1 ∧ (∀ c ∈ chain, c.Certified) ∧
      CertifiedChain 1 k chain :=
  Silmaril.Proofs.Jitawa.Heap.reach_level_requires_certified_chain h h1 hk

theorem witness_replay_soundness [DecidableEq D] {h : DenseArena D → D}
    {check : SExp D → Bool} {S T : Store D (DenseArena D)} {act : ProofAction D}
    (hS : Store.Sound h S) (hT : Store.Sound h T)
    (hinj : Store.InjOn h (fun c => S.Holds c ∨ T.Holds c)) (hrec : act.Recorded S)
    (hdeps : ∀ d ∈ act.deps, (T d).isSome) (hacc : runAction h check S act = .accepted) :
    runAction h check T act = .accepted :=
  Silmaril.Proofs.Jitawa.Heap.witness_replay_soundness hS hT hinj hrec hdeps hacc

end Silmaril.Jitawa.Heap

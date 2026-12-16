module

public import Silmaril.SSA.LawsAudit.Ambiguous.Defs
import Silmaril.Proofs.SSA.LawsAudit.Ambiguous.Thms

/-!
# Why the ghost laws need side conditions

New witnesses for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/equations.md`
§§4.1 and 4.8. See `NOTICES/KrishnaswamiSSA`. Both framed endpoint
triples hold on the standard heap with unrestricted ghost steps.
-/

public section

namespace SSA.LawsAudit.Ambiguous

open Nom SepAlg Machine Ref SSA.Std
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "M" => Model.M (model 𝔸)
local notation "H" => Heap 𝔸

/-- These are failures on the unrestricted machine. The pinned concurrent
machine faults at either ambiguous step, even on an inhabited input. -/
theorem rejected (w : H) :
    ¬ (blank 𝔸).Functional ∧ ¬ (blank 𝔸).Determinate ∧
    (model 𝔸).Mt.step (observeA (.base .loc) (blank 𝔸)) w = none ∧
    (model 𝔸).Mt.step (exhaleA (.base .loc) (blank 𝔸)) w = none :=
  Proofs.rejected w

/-- Public witnesses are exactly the names in the current heap's support,
including names stored as values. Other witnesses are private. -/
theorem public_iff (w : H) (x : 𝔸) :
    (M).ExitsTo (ask 𝔸) w (Res.mk ∅ (x, w)) ↔ x ∈ supp w :=
  Proofs.public_iff w x

/-- The proposed witness satisfies the footprint. Observation can still
return a different witness. Both triples preserve the original part. -/
theorem observation (l k : 𝔸) (h : k ≠ l) :
    let w := Heap.single l (.num 0)
    w ∈ star ((blank 𝔸).sat k) Set.univ ∧
    (M).Triple (see 𝔸) {w} {v | v.2 = w} ∧
    (M).Triple (Tree.ret k) {w} {v | v.2 = w} ∧
    (M).out (see 𝔸) w ≠ (M).out (Tree.ret k) w :=
  Proofs.observation l k h

/-- The exhale continuations agree whenever the reply equals the
specified witness, as required by the congruence premise. The prefixes
are both valid and return different sets of outcomes. -/
theorem congruence (l k : 𝔸) (h : k ≠ l) :
    let w := Heap.single l (.num 0)
    let changed := (ask 𝔸).bind fun _ => Tree.ret k
    star ((blank 𝔸).sat k) {w} = {w} ∧
    (∀ x : 𝔸, x = k → (M).Agree (Tree.ret x) (Tree.ret k) {w}) ∧
    (M).Triple (ask 𝔸) {w} {v | v.2 = w} ∧ (M).Triple changed {w} {v | v.2 = w} ∧
    (M).out (ask 𝔸) w ≠ (M).out changed w :=
  Proofs.congruence l k h

/-- The two independent exhale families remove the same resources
in either order. Only the earlier query can return the key publicly. -/
theorem exchange (l : 𝔸) :
    let w := Heap.single l (.num 0)
    (M).Triple (early l) {w} {v | v.2 = emp} ∧
    (M).Triple (late l) {w} {v | v.2 = emp} ∧
    (M).out (early l) w ≠ (M).out (late l) w :=
  Proofs.exchange l

end SSA.LawsAudit.Ambiguous

module

public import Silmaril.SSA.AssertionCompleteness.Schema.Defs
import Silmaril.Proofs.SSA.AssertionCompleteness.Schema.Limit

/-!
# Non-enumerability under arbitrary interpretations

New proofs of Neel Krishnaswami's K2 limit. In particular, `K` can
be all models, all interpretations on the standard heap, or just
`naturals`. The witness template is independent of this choice.
-/

public section

namespace Silmaril.SSA.AssertionCompleteness.Schema

open _root_.SSA
open Nat.Partrec (Code)

/-- One fixed tuple of label terms recognizes non-halting by equality
to the infinite back edge. Its programs contain no action symbols. -/
theorem universal_template :
    ∃ t : Template, (∀ n, Pure (t.region n)) ∧
      ∀ (K : World → Prop), K naturals →
        ∀ n, t.Valid K n ↔ ¬ ((Denumerable.ofNat Code n).eval 0).Dom :=
  Proofs.universal_template

/-- C0, schematic version. The symbols need no assumed laws. -/
theorem schematic_limit :
    ∃ t : Template, (∀ n, Pure (t.region n)) ∧
      ∀ (K : World → Prop), K naturals → ¬ REPred (t.Valid K) :=
  Proofs.schematic_limit

/-- No sound proof system with recursively enumerable theorems on the
template is complete. Soundness in just the witness model suffices. -/
theorem effective_gap :
    ∃ t : Template, (∀ n, Pure (t.region n)) ∧
      ∀ (K : World → Prop), K naturals → ∀ proves : ℕ → Prop, REPred proves →
        (∀ n, proves n → Equivalent (realize naturals.model (t.region n)) spin) →
        ∃ n, t.Valid K n ∧ ¬ proves n :=
  Proofs.effective_gap

/-- Transfer to external syntax codings. Only prefixing by the fixed
successor and applying the fixed final context need to be computable. -/
theorem Template.computable_region (t : Template) {α β : Type} [Primcodable α] [Primcodable β]
    (a : Arrow .unit V → α) (b : Reg S [] (.arr .unit) → β) {s : α → α} {f : α → β}
    (hs : Computable s) (hf : Computable f)
    (hs' : ∀ u, a (.slet t.succ u) = s (a u))
    (hf' : ∀ u, b (.app (.slet t.run u) .unit) = f (a u)) :
    Computable (fun n => b (t.region n)) :=
  Proofs.computable_region t a b hs hf hs' hf'

end Silmaril.SSA.AssertionCompleteness.Schema

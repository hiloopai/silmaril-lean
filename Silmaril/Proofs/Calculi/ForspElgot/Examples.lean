module

public import Silmaril.Calculi.ForspElgot.Examples.Defs
public import Silmaril.Calculi.ForspElgot.Thms

/-! # Deriving all replies by the symbolic sequencing laws -/

public section
namespace Silmaril.Calculi.ForspElgot.Examples.Proofs

open Forsp Elgot
open scoped Elgot.Nondet

theorem askThenQuote_iff (enabled : Bool) (stack : List A.Value)
    (r : Except (Fault String) A.Value × A.Store) :
    r ∈ₘ ((guest enabled).expression askThenQuote).run.run (initial stack) ↔
      enabled = true ∧
        (r = (.ok (.data 42), { initial stack with world := 1 }) ∨
          r = (.error (.primitive "refused"), { initial stack with world := 2 })) := by
  let rules := ForspMeta.Choice.lang
  let h := relational (ForspMeta.Choice.spec enabled)
  let tail : A.Value := .pair (.sym rules.quote) (.pair (.data 42) .nil)
  let st := initial stack
  change r ∈ₘ (code rules h (.pair (.sym "ask") tail) st >>= pure ∘ valueResult) ↔ _
  rw [code_symbol _ _ _ (by decide)]
  change r ∈ₘ ((applyValue rules h (.prim ()) st >>= after (code rules h tail)) >>=
    pure ∘ valueResult) ↔ _
  rw [applyValue_prim, bind_assoc, bind_assoc, Nondet.mem_bind_iff]
  have replies (a : A.Reply) : a ∈ₘ h () st ↔ a ∈ ForspMeta.Choice.replies enabled () st := Iff.rfl
  simp only [replies, ForspMeta.Choice.replies]
  cases enabled
  · simp
  · simp [respond, after, tail, code_quote, valueResult, st, Nondet.mem_pure_iff]
    rfl

end Silmaril.Calculi.ForspElgot.Examples.Proofs

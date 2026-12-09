module

public import Silmaril.Computability.Pds.Checker.Thms

/-!
# The encoded checker, run

One valid instance, one that fails the strengthened validation, and malformed strings —
decided and charged by computation.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Checker.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Checker

/-- A two-state query whose one rule pops the one letter with no obligations — the vacuous
rule — so the system reaches anything from the queried configuration. -/
def q0 : Query :=
  { states := [Sum.inl 0, Sum.inr 0]
    letters := [0]
    rules := [⟨0, 0, []⟩]
    edges := []
    final := [Sum.inl 0]
    queryState := Sum.inl 0
    stack := [0] }

/-! ## A valid instance

Accepted, and by `Thms.decideEncodedReach_eq_true_iff` that acceptance **is** a reachability
statement about the encoded system and the encoded automaton's configuration set. -/

example : valid q0 = true := by decide

example : decideEncodedReach (encQuery q0) = true := by decide

/-- The reachability statement the acceptance carries, obtained from the checker's
computation through the `iff`. -/
theorem q0_reaches :
    q0.system.Reaches (configSet q0.automaton) (queryConfig q0) := by
  have h := (decideEncodedReach_eq_true_iff (encQuery q0)).1 (by decide)
  obtain ⟨q, hq, -, hr⟩ := h
  rw [decQuery_encQuery q0, Option.some.injEq] at hq
  subst hq
  exact hr

/-! ## The charge, computed

Decoding 39, validating 17, the solver core 67: 123 in total at `cmp := 1`. -/

example : (decQueryC (encQuery q0)).cost = 39 := by decide

example : validCost 1 q0 = 17 := by decide

example : encodedChargeTotal 1 (encQuery q0) = 123 := by decide

example : 39 + 17 + 67 = 123 := by decide

/-! ## The strengthened validation really is stronger

`qBad`'s single edge has a **control root** as an obligation. That passes
`Encode.Query.wellFormed` — the obligation list is canonical and drawn from the declared
states — but fails `valid`, because the solver's soundness needs no edge into a root. So the
two checks genuinely differ, and the earlier topic's `decideEncoded` keeps its own
semantics. -/

/-- The same query with an edge whose obligation is a control root. -/
def qBad : Query := { q0 with edges := [⟨Sum.inl 0, 0, [Sum.inl 0]⟩] }

example : Query.wellFormed qBad = true := by decide

example : valid qBad = false := by decide

example : decideEncodedReach (encQuery qBad) = false := by decide

/-- An invalid query is paid for by the decoder and the validator only: the solver is not
run. -/
example : encodedChargeTotal 1 (encQuery qBad) = 70 := by decide

/-! ## Malformed strings

A long run of unary ticks with no terminator is scanned once and rejected — the charge is
linear in the string, not a blow-up. The empty string is rejected too. -/

example : decideEncodedReach (List.replicate 40 Tok.u) = false := by decide

example : encodedChargeTotal 1 (List.replicate 40 Tok.u) = 41 := by decide

example : decideEncodedReach [] = false := by decide

example : decQuery (List.replicate 40 Tok.u) = none := by decide

/-- The proved bound holds on these inputs, with the usual enormous slack: the encoding is
25 tokens and the whole charge is 123, against `2 ^ (188 · 25 + 190)`. -/
example : (encQuery q0).length = 25 := by decide

end Silmaril.Computability.Pds.Checker.Examples

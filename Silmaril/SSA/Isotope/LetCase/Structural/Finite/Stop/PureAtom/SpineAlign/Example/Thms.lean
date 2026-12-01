module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineAlign.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineAlign.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineAlign.Example

/-! # Spines of different lengths and arguments

Every program returns its last reply.
- `length_ne`: `ask()` and `ask(); relay(r₀)` are separated, because their
  spines have different lengths.
- `arg_ne`: `ask(); relay(r₀)` and `ask(); relay(x)` are separated, because
  their second requests have different arguments.
- `complete_lengths`: `spines_iff` for the first pair of spines, with any
  pure product-calling leaves. Its hypotheses are discharged: a separated
  input exists and the atom replies are inhabited.

Each separation comes from spine alignment, not from a hand-computed run.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineAlign.Example

open LocallyNameless (AbortEquiv Derivation Pure Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)
open Spine.Example

theorem length_ne :
    ¬ ValidAt false (askOnly.derivation oneAtom (.id _) (lastReply (Δ := oneAtom.snoc (.base ())) rfl))
      (relayReply.derivation oneAtom (.id _)
        (lastReply (Δ := (oneAtom.snoc (.base ())).snoc (.base ())) rfl)) :=
  ExampleProofs.length_ne

theorem arg_ne :
    ¬ ValidAt false
      (relayReply.derivation oneAtom (.id _)
        (lastReply (Δ := (oneAtom.snoc (.base ())).snoc (.base ())) rfl))
      (relayInput.derivation oneAtom (.id _)
        (lastReply (Δ := (oneAtom.snoc (.base ())).snoc (.base ())) rfl)) :=
  ExampleProofs.arg_ne

theorem complete_lengths {body : Tm Empty RelayOp 2} {body' : Tm Empty RelayOp 3} {D : Ty Unit}
    (d : Derivation RelayOp Γ₀ (oneAtom.snoc (.base ())) body D)
    (d' : Derivation RelayOp Γ₀ ((oneAtom.snoc (.base ())).snoc (.base ())) body' D)
    (hp : Pure (false : Bool) body) (hc : ProdCalls (α := Unit) false body)
    (hp' : Pure (false : Bool) body') (hc' : ProdCalls (α := Unit) false body') :
    AbortEquiv false Γ₀ oneAtom (askOnly.term oneAtom (.id _) body)
        (relayReply.term oneAtom (.id _) body') D ↔
      ValidAt false (askOnly.derivation oneAtom (.id _) d)
        (relayReply.derivation oneAtom (.id _) d') :=
  spines_iff ExampleProofs.pureSum ExampleProofs.input_separated ExampleProofs.ask_inhabited
    ExampleProofs.askSpine_effectful ExampleProofs.spine_effectful askOnly relayReply
    (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) d d' hp hc hp' hc'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineAlign.Example

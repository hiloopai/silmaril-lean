module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSched.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSched.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSched.Example

/-! # Scheduled spines after a lookup

The shared tree is `case find(x) of inl a ⇒ leaf | inr _ ⇒ leaf`.
- `complete`: `ControlTree.sched_iff` applies to any fills satisfying
  `SchedOK`, for instance those of `early`, `late`, `sendReply` and
  `sendPayload` (`fills_ok`).
- `moved_equal`, `moved_valid`: `[look(a)]; r ← relay(a); [find(r)]` and
  `[]; r ← relay(a); [look(a), find(r)]` are natively, hence validly, equal.
  The payload-keyed `look(a)` moves across the request, and the reply-keyed
  `find(r)` stays after it. Both replay to the same request-first program.
- `reply_ne_payload`: after the same scheduled lookups, sending the reply `r`
  is separated from sending the case payload `a`. The proof uses the
  admissible choice `find(input 0) = inl (input 5)` and the reply `input 7`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSched.Example

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem pureSum : PureSum (α := Unit) (Φ := SchedOp) false := ExampleProofs.pureSum

theorem keysOK : tree.KeysOK false .root := ExampleProofs.keysOK

theorem fills_ok :
    tree.SchedOK false .root (fillAtom early) ∧ tree.SchedOK false .root (fillAtom late) ∧
      tree.SchedOK false .root (fillUnit sendReply) ∧ tree.SchedOK false .root (fillUnit sendPayload) :=
  ⟨ExampleProofs.fillAtom_ok ExampleProofs.early_ok ExampleProofs.early_avoids,
    ExampleProofs.fillAtom_ok ExampleProofs.late_ok ExampleProofs.late_avoids,
    ExampleProofs.fillUnit_ok (ExampleProofs.sendLeaf_ok 0 rfl) (ExampleProofs.sendLeaf_avoids 0 rfl),
    ExampleProofs.fillUnit_ok (ExampleProofs.sendLeaf_ok 1 rfl) (ExampleProofs.sendLeaf_avoids 1 rfl)⟩

theorem complete {C : Ty Unit} (F F' : tree.SchedFill C) (hF : tree.SchedOK false .root F)
    (hF' : tree.SchedOK false .root F') :
    AbortEquiv false Γ₀ oneAtom (tree.schedTerm F) (tree.schedTerm F') C ↔
      ValidAt false (tree.schedDerivation F) (tree.schedDerivation F') :=
  ControlTree.sched_iff pureSum tree F F' keysOK hF hF'

theorem moved_equal :
    Equiv false Γ₀ oneAtom (tree.schedTerm (fillAtom early)) (tree.schedTerm (fillAtom late))
      (.base ()) :=
  ExampleProofs.moved_equal

theorem moved_valid :
    ValidAt false (tree.schedDerivation (fillAtom early)) (tree.schedDerivation (fillAtom late)) :=
  validAt_of_abortEquiv _ _ (.equiv moved_equal)

theorem reply_ne_payload :
    ¬ ValidAt false (tree.schedDerivation (fillUnit sendReply))
      (tree.schedDerivation (fillUnit sendPayload)) :=
  ExampleProofs.reply_ne_payload

theorem reply_ne_payload_native :
    ¬ AbortEquiv false Γ₀ oneAtom (tree.schedTerm (fillUnit sendReply))
      (tree.schedTerm (fillUnit sendPayload)) .unit :=
  fun h => reply_ne_payload ((complete _ _ fills_ok.2.2.1 fills_ok.2.2.2).mp h)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSched.Example

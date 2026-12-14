module

public import Silmaril.Calculi.Forth.ForspBridge.Institution.Defs

/-! # Projected Forsp models for Forth observations -/

@[expose] public section
namespace Silmaril.Calculi.Forth.ForspBridge.Model
open CategoryTheory

variable {X : Vocabulary} (M : Model X) {I O : Type} {Z : Type*}

/-- The machine and names are unchanged. The view relates full Forth
input/output pairs to labels, encoded as Forsp model input/output pairs.
Both constraints refer to the same initial store and the same execution. -/
def projectHost (v : M.guest.target.Store × M.guest.target.Reply → Z → Prop)
    (pack : Z → I × O) : ForspCategory.Model (signature X.alphabet) :=
  { M.host with I, O, view := {
      input := fun _ st => ∃ s, store M.target s = st
      output := fun i st y o => ∃ s r z, store M.target s = st ∧
        Represents M.target r y ∧ v (s, r) z ∧ pack z = (i, o) } }

/-- Forget the worlds and the faulting stack, keeping the input stack
and the success stack or fault tag. -/
def stackHost : ForspCategory.Model (signature X.alphabet) :=
  M.projectHost (fun io e => (io.1.stack, io.2.outcome) = e) id

/-- The original pure interpreter, realized in the paired models. -/
def ofLegacy (L : Institution.Model X.alphabet Presentation.sig)
    (hi : Function.Injective L.names.name) [DecidableEq L.target.sig.Name]
    (es : Embedding.Entries L.target.sig.Atom L.target.sig.Name L.target.sig.Op)
    (hd : ∀ n, lookup n es = L.target.machine.dict n) : Model X where
  guest := L.lift
  injective := hi
  eqName := (inferInstance : DecidableEq L.target.sig.Name)
  target := Embedding.Target.lift es L.target.machine
  implements := congrArg (fun d => Effects.Rules.mk d L.target.machine.test) (funext hd).symm

end Silmaril.Calculi.Forth.ForspBridge.Model

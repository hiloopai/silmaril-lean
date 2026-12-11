module

public import Silmaril.Logic.Lem.Datatype.Nested.Link.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Read

/-! # Matching the original declaration and its operators after every continuation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Link
open Elaboration Reconstruction.Whole
variable (S : Nested.Family) (ledger : Source.Env)

def contract : Contract :=
  fun {_ v} _ s decl p _ => Installed S ledger s decl p v.frame

/-- The same lexical formation and publication work at every later frame. -/
def law : Contract.Law (contract S ledger) :=
  fun {_ v _ s decl p} _ => ∃ d, decl.val = .types [d] ∧ ∃ b : Formed S ledger s d,
    p = publication b.val.val ∧ ∀ {u}, Extension v u → Exposes u.frame b.val.val

def profile : Profile := { Profile.ordinary with install := contract S ledger }

def alignment : Alignment (profile S ledger) :=
  ⟨Alignment.ordinary.code, Alignment.ordinary.ok, law S ledger⟩

theorem certificate {w v s decl p} (e : Extension w v) (h : Installed S ledger s decl p v.frame) :
    ∃ x : Reconstruction.Whole.Installation (contract S ledger) e s decl p, law S ledger x := by
  obtain ⟨d, eq, b, pub, ok⟩ := h
  cases decl; cases eq
  exact ⟨⟨fun i => i.elim0, ⟨d, rfl, b, pub, ok⟩, fun i => i.elim0⟩, d, rfl, b, pub, fun f => ok.after f⟩

def reader (t : Surface.Target) : Reader (alignment S ledger) (some (rules S ledger t)) where
  expression := (Reader.ordinary (some (rules S ledger t))).expression
  install hr i := some ⟨certificate S ledger i.extension (installed S ledger i hr)⟩

end Silmaril.Logic.Lem.Datatype.Nested.Link

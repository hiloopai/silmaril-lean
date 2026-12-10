module

public import Silmaril.Calculi.Forth.Languages.Maps
import Silmaril.Proofs.Calculi.Forth.Languages.Execution

/-! # Operational equivalence of the three word languages -/

public section

namespace Silmaril.Calculi.Forth

/-- Decoding consumes no machine steps. -/
theorem RawLanguage.run_expose (R : RawLanguage) (n : Nat) (ws : List R.Token)
    (s : List R.model.sig.Atom) :
    R.run n ws s = (RawLanguage.expose.obj R).machine.run n ⟨R.lower ws, s, []⟩ := rfl

/-- Native dictionary entries execute as one-word bodies in the explicit model. -/
theorem NamedLanguage.run_expose (Y : NamedLanguage) (n : Nat)
    (ws : List (NamedWord Y.sig)) (s : List Y.sig.Atom) :
    Y.run n ws s = (NamedLanguage.expose.obj Y).machine.run n ⟨ws.map NamedWord.lower, s, []⟩ :=
  rfl

namespace Presentation

theorem run_raw (X : Presentation) (n : Nat) (ws : List X.sig.Word) (s : List X.sig.Atom) :
    (raw.obj X).run n ws s = X.machine.run n ⟨ws, s, []⟩ := by
  change X.machine.run n ⟨ws.map id, s, []⟩ = _
  rw [List.map_id]

variable {X : Presentation} {ws : List X.sig.Word} {s : List X.sig.Atom}
variable {o : Outcome X.sig.Atom} {n : Nat}

/-- Even a suspended source budget has a matching observation at some
target budget in this interval. The witnesses need not be uniform. -/
theorem hide_align (X : Presentation) (n : Nat) (ws : List X.sig.Word) (s : List X.sig.Atom) :
    ∃ k, n ≤ k ∧ k ≤ 3 * n ∧
      (hide.obj X).run k (nameCode ws) s = X.machine.run n ⟨ws, s, []⟩ :=
  Languages.Proofs.aligned X n ws s

/-- Hiding an operation adds a dictionary dispatch and a return. -/
theorem hide_forward (h : X.machine.run n ⟨ws, s, []⟩ = some o) :
    (hide.obj X).run (3 * n) (nameCode ws) s = some o :=
  Languages.Proofs.forward h

theorem hide_backward (h : (hide.obj X).run n (nameCode ws) s = some o) :
    X.machine.run n ⟨ws, s, []⟩ = some o :=
  Languages.Proofs.backward h

/-- Hiding and re-exposing changes the dictionary and the cost, but preserves
and reflects each finite outcome, including every fault. -/
theorem hide_eval_iff :
    Eval X.machine ⟨ws, s, []⟩ o ↔
      Eval (NamedLanguage.expose.obj (hide.obj X)).machine
        ⟨(nameCode ws).map NamedWord.lower, s, []⟩ o :=
  Languages.Proofs.evaluation

theorem hide_diverges_iff :
    (∀ n, X.machine.run n ⟨ws, s, []⟩ = none) ↔
      (∀ n, (hide.obj X).run n (nameCode ws) s = none) :=
  Languages.Proofs.divergence

end Presentation

namespace RawLanguage

variable {R : RawLanguage} {ws : List R.Token} {s : List R.model.sig.Atom}
variable {o : Outcome R.model.sig.Atom} {n : Nat}

theorem hide_forward (h : R.run n ws s = some o) :
    (hide.obj R).run (3 * n) (Presentation.nameCode (R.lower ws)) s = some o :=
  Presentation.hide_forward h

theorem hide_backward
    (h : (hide.obj R).run n (Presentation.nameCode (R.lower ws)) s = some o) :
    R.run n ws s = some o :=
  Presentation.hide_backward h

theorem hide_iff :
    (∃ n, R.run n ws s = some o) ↔
      ∃ k, (hide.obj R).run k (Presentation.nameCode (R.lower ws)) s = some o :=
  ⟨fun ⟨n, h⟩ => ⟨3 * n, hide_forward h⟩, fun ⟨n, h⟩ => ⟨n, hide_backward h⟩⟩

end RawLanguage
end Silmaril.Calculi.Forth

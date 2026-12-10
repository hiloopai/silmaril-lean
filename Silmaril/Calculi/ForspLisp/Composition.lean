module

public import Silmaril.Calculi.ForspLisp.Thms
public import Silmaril.Calculi.ForspMeta.Thms

/-! # Optional composition with the Forsp self-interpreter -/

public section
namespace Silmaril.Calculi.ForspLisp

/-- The generic relation admits this independent Lisp semantics as its guest. -/
theorem realizes (p : Profile) :
    ForspMeta.Realizes (fun n e t => run p n (.start e) = t)
      Host.rules (Forsp.graph (Host.handler p)) Host.start
      (fun st => Host.observe (.done st)) Host.budget := by
  intro n m e t h
  simp [Forsp.run_iff, run_start h, Host.output, Host.observe]

/-- Quoting the entire intermediate Forsp configuration composes the budgets.
The outer interpreter need not know any Lisp syntax. -/
theorem realizes_nested (p : Profile) :
    ForspMeta.Realizes (fun n e t => run p n (.start e) = t)
      ForspMeta.rules (Forsp.graph (ForspMeta.handler Host.rules (Host.handler p)))
      (fun n e => ForspMeta.start (Host.budget n) (Host.start n e))
      (fun st => (ForspMeta.decode (.done st)).bind
        (ForspMeta.onDone (fun inner => Host.observe (.done inner))))
      (ForspMeta.budget ∘ Host.budget) :=
  (realizes p).comp (ForspMeta.realizes Host.rules (Host.handler p))

/-- Executable Lisp in Forsp in Forsp, including live states and errors. -/
theorem interpret_nested (p : Profile) (n : Nat) (e : Datum) :
    (ForspMeta.interpret Host.rules (Host.handler p) (Host.budget n) (Host.start n e)).bind
      Host.observe = some (run p n (.start e)) := by
  rw [ForspMeta.interpret_eq, Option.bind_some]
  exact interpret_eq p n e

end Silmaril.Calculi.ForspLisp

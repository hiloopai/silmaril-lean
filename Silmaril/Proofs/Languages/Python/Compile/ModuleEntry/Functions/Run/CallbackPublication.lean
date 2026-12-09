module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Defs

public section
namespace Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.CallbackPublication

open Silmaril.Languages.Python
open Compile.ModuleEntry.Functions.Run
open SelectedCallback
open Core.Closure (Function Value)
open Core.Closure.Executor (CodeTable GlobalLookup)
open Core.Module.SeededCall (Namespace)
open SelectedTupleEquality (Stop)

theorem selection_keeps_publication (lookup : String → Except Stop Value) (table : CodeTable)
    (publication : Function) (site : Site) (diagnostic : Option String) (selected : Selected)
    (checked : select lookup table publication site diagnostic = .ok selected) :
    selected.closure = publication ∧ selected.callback = site.callback := by
  unfold select at checked
  simp only [bind, Except.bind, throwThe, throw, MonadExceptOf.throw, pure, Except.pure] at checked
  repeat' first | contradiction | split at checked
  simp_all
  subst selected
  exact ⟨rfl, rfl⟩

theorem seeded_keeps_publication (space : Namespace) (globals : GlobalLookup)
    (witness next : Seeded.AdjacentPublication) (outer : String) (selected : Selected)
    (state : Core.Closure.Executor.State)
    (kept : (Seeded.settleAdjacentCallback space globals witness outer selected state).retained = some next) :
    next = witness ∧ selected.retainsPublication globals state = true := by
  unfold Seeded.settleAdjacentCallback at kept
  dsimp only at kept
  generalize Seeded.observeCallback space ⟨selected.expected, selected.diagnostic.elim .empty .text⟩ state = result at kept
  obtain ⟨result, heap⟩ := result
  cases result with
  | error failure => simp at kept
  | ok observation => split at kept <;> simp_all

end Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.CallbackPublication

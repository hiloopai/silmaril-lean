module

public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Scope

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter.Proofs
open Core Elaboration

variable (P : Prepared) (s : Scope) (ds : List Surface.TypeDef)
  (b : Source.Batch s.path (environment P.ledger s.visible ds) ds)

theorem retained (g : Family) (mem : g ∈ P.families) :
    g.schema.group.Realizes (b.checked.install P.types) ∧
    g.schema.protectedHeads ⊆ (remember b P.ledger).heads := by
  have old : g.schema.protectedHeads ⊆ b.scope.heads :=
    fun _ hc => Source.Groups.heads b.declared (P.covers g mem hc)
  have agrees : Agrees g.schema.protectedHeads (b.checked.install P.types) P.types :=
    fun c hc => b.checked.agrees P.types c (old hc)
  refine ⟨(P.realizes g mem).congr ?_ ?_, fun _ hc => List.mem_append_right _ (old hc)⟩
  · exact fun c hc => agrees c (List.mem_append_right _ hc)
  · exact fun i => agrees _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))

end Silmaril.Logic.Lem.Datatype.Adapter.Proofs

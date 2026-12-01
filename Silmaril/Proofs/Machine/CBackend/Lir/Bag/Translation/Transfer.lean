module

public import Silmaril.Machine.CBackend.Lir.Bag.Translation.Defs

@[expose] public section
namespace Silmaril.Machine.Lir.Bag.Proofs

variable {Method R Hook Target : Type} [DecidableEq R]
  {bag : Lir.Bag Method R} {link : Installation R} {watch : FuncId → Option Hook}

theorem transfer {f args mem post} {scopedRun ambient : Target → Prop} {targetPost : Target → Prop}
    (canonical : bag.MethodContract link watch f args mem post)
    {resultRel : List (Receipt Hook) → List Word → Memory → Target → Prop}
    (validation : ∀ start, link.program.start f args mem = some start →
      ReturnValidation bag link watch start scopedRun ambient resultRel)
    (postcondition : ∀ calls values out result,
      resultRel calls values out result → post calls values out → targetPost result) :
    (∃ result, scopedRun result) ∧ ∀ result, ambient result → targetPost result := by
  obtain ⟨start, entry, ⟨calls, values, out, run⟩, all⟩ := canonical
  have witness := validation start entry
  refine ⟨witness.progress calls values out run, ?_⟩
  intro result returned
  obtain ⟨calls, values, out, run, related⟩ := witness.returns result returned
  exact postcondition calls values out result related (all calls values out run)

end Silmaril.Machine.Lir.Bag.Proofs

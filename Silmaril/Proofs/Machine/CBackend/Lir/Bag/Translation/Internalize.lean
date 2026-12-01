module

public import Silmaril.Machine.CBackend.Lir.Bag.Translation.Defs

@[expose] public section
namespace Silmaril.Machine.Lir.Bag.Proofs

variable {Method R Hook : Type} [DecidableEq R]
  {bag combined : Lir.Bag Method R} {link : Installation R} {watch : FuncId → Option Hook}

private theorem atOwned {start calls values mem} (run : bag.Run link watch start calls values mem) :
    bag.Owns start.point.func := by
  cases run <;> assumption

private theorem prependRun {start last} {step : State R → State R → Prop}
    (path : Relation.ReflTransGen step start last)
    (within : ∀ u v, step u v → combined.Owns u.point.func ∧
      Step link.program u v ∧ combined.Owns v.point.func)
    {calls values mem} (tail : combined.Run link watch last calls values mem) :
    combined.Run link watch start calls values mem := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact tail
  | head step _ ih =>
    obtain ⟨owns, retires, stays⟩ := within _ _ step
    exact .next owns retires stays ih

theorem internalize (imports : bag.Imports link watch)
    (owners : ∀ {f}, bag.Owns f → combined.Owns f) (keep : FuncId → Bool)
    (provider : ∀ f hook, watch f = some hook → keep f = false →
      ∀ g ∈ link.provider f, combined.Owns g)
    {start calls values mem} (run : bag.Run link watch start calls values mem) :
    combined.Run link (fun f => if keep f then watch f else none)
      start (calls.filter fun r => keep r.target) values mem := by
  induction run with
  | ret owns step => exact .ret (owners owns) step
  | next owns step stays _ ih => exact .next (owners owns) step (owners stays) ih
  | @invoke s entry last resume f hook args results vals locs outs calls values mem
      owns watched site inputs enters target body exitSite outputs returns resumes rest ih =>
    cases kept : keep f
    · have owned := provider f hook watched kept
      have entered : combined.Owns entry.point.func := target ▸ owned f (imports f hook watched).1
      have ended : combined.Owns last.point.func := by
        cases body with
        | refl => exact entered
        | tail _ edge => exact owned _ edge.2.1
      simpa only [List.filter_cons, kept, Bool.false_eq_true, ↓reduceIte] using
        (Bag.Run.next (owners owns) enters entered
          (prependRun body (fun u v edge => ⟨owned _ edge.1, edge.2.2.2, owned _ edge.2.1⟩)
            (.next ended returns (owners (atOwned rest)) ih)))
    · rw [List.filter_cons, show keep (Receipt.target ⟨hook, f, vals, outs, entry.mem, resume.mem⟩) = true
        from kept, ite_eq_left rfl]
      refine .invoke (owners owns) (by simp [kept, watched]) site inputs enters target ?_
        exitSite outputs returns resumes ih
      exact Relation.ReflTransGen.mono
        (fun u v edge => ⟨edge.1, edge.2.1, fun g args results fetch => by
          simp [edge.2.2.1 g args results fetch], edge.2.2.2⟩) _ _ body

end Silmaril.Machine.Lir.Bag.Proofs

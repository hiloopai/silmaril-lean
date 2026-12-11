module

public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Local.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written.Proofs
open Elaboration Reconstruction Library.Lists
open Recursion.Source.Written (decl)
open Recursion.Source.Written.Curried (all readable)
variable {w v : World} {s : Scope} {span : Surface.Span} {ts : Surface.Targets}
  {r : Elaboration.Rules} {b : Source.Binding} {pub : Publication}

theorem ordered (p : Lem.Standard.Prepared .hol) (arb : Library.Collections.Ordered.Arbitrary) :
    ∀ ts bs, Source.Governed (Library.Collections.Ordered.policy p arb) (.value (.recursive ts bs)) := by
  intro ts bs
  obtain ⟨plain, step⟩ := p.governsRecursion ts bs
  constructor
  · intro w s i out v h
    rcases h with x | x
    · cases x with
      | op _ _ _ _ _ _ origin => cases origin
    · exact plain _ _ _ _ _ x
  · intro w s i out v cs h
    exact h.elim False.elim (step _ _ _ _ _ _)

theorem job (e : Extension w v) (hr : w.rules = some r)
    (only : Local.Owns r w.frame s (decl span ts [b]) pub v.frame)
    (ok : readable w.frame v.frame s b) (auth : Authorized w v s (decl span ts [b]) pub) :
    ∃ x : Whole.Installation (contract r.target) e s (decl span ts [b]) pub, law r.target x := by
  have on : w.rules.isSome := by simp [hr]
  have std : Source.Standard w.frame := ⟨w.dataLaw on, w.listsLaw on⟩
  obtain ⟨r', he, a | ⟨cs, st, checked⟩⟩ := auth <;> cases Option.some.inj (he.symm.trans hr)
  · rcases only.1 a with u | h | ⟨_, _, _, _, _, _, bad, _⟩ | ⟨_, _, _, _, _, bad, _⟩
    · obtain ⟨x, hx⟩ := installed e u
      exact ⟨x.right, .inr ⟨x, rfl, hx⟩⟩
    · obtain ⟨x, hx⟩ := Source.Written.aligned (C := all r.target) e (fun _ g => .inl g) std h
      exact ⟨x.left, .inl ⟨x, rfl, .inl hx⟩⟩
    · cases bad
    · cases bad
  · obtain ⟨x, hx⟩ := Source.Written.Curried.step_job e std ok (only.2 _ st) checked
    exact ⟨x.left, .inl ⟨x, rfl, hx⟩⟩

theorem multiple (only : Governed r) (a b : Source.Binding) (bs : List Source.Binding) :
    Source.Governed r (.value (.recursive ts (a :: b :: bs))) := by
  refine ⟨fun w s i p v h => ?_, fun w s i p v cs h => only.2 _ _ _ _ _ _ _ _ h⟩
  rcases only.1 _ _ _ _ _ _ _ h with u | h
  · have bad := u.2.1
    simp [Unfoldr.accepts, Unfoldr.selected] at bad
  · exact h

end Silmaril.Logic.Lem.Recursion.Unfold.Written.Proofs

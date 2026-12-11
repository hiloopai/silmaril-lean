module

public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Local.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written.Local.Proofs
open Reconstruction Elaboration Library.Lists
open Recursion.Source.Written (decl)
variable {w v : World} {r : Elaboration.Rules} {s : Scope} {span : Surface.Span} {ts : Surface.Targets}
  {p : Publication} {a b : Source.Binding} {bs : List Source.Binding}

theorem multiple (hr : w.rules = some r)
    (only : Owns r w.frame s (decl span ts (a :: b :: bs)) p v.frame)
    (auth : Authorized w v s (decl span ts (a :: b :: bs)) p) :
    Source.GroupDeclares r.target w.frame s (decl span ts (a :: b :: bs)) p v.frame ∨
    ∃ cs, Spine.Step r.target w.frame s (decl span ts (a :: b :: bs)) p v.frame cs ∧
      ∀ c ∈ cs, c.Lowered (w := w) := by
  obtain ⟨r', he, plain | ⟨cs, st, checked⟩⟩ := auth <;> cases Option.some.inj (he.symm.trans hr)
  · rcases only.1 plain with u | h | ⟨_, _, _, _, _, _, bad, _⟩ | ⟨_, _, _, _, _, bad, _⟩
    · have bad := u.2.1
      simp [Unfoldr.accepts, Unfoldr.selected] at bad
    · exact .inl h
    all_goals cases bad
  · rcases only.2 cs st with h | h | h | h | h | h | h
    · exact .inr ⟨cs, h, checked⟩
    · obtain ⟨_, _, _, _, bad, _⟩ := h; cases bad
    · obtain ⟨_, _, bad, _⟩ := h; cases bad
    all_goals obtain ⟨_, _, _, bad, _⟩ := h; cases bad

theorem interpreted (hr : w.rules = some r)
    (only : Owns r w.frame s (decl span ts (a :: b :: bs)) p v.frame)
    (absent : ∀ n ∈ p.values, (v.frame.bodyAt (s.key n)).isNone)
    (auth : Authorized w v s (decl span ts (a :: b :: bs)) p) :
    Source.GroupDeclares r.target w.frame s (decl span ts (a :: b :: bs)) p v.frame := by
  rcases multiple hr only auth with h | ⟨_, ⟨z, o, u, _, _, rfl, _, _, _, out⟩, _⟩
  · exact h
  · have bad := absent (Source.name z) (by simp)
    rw [out] at bad
    simp [Spine.Plan.output, Spine.extendFrame, World.frame, World.extend, World.extendAt] at bad
    cases bad

end Silmaril.Logic.Lem.Recursion.Unfold.Written.Local.Proofs

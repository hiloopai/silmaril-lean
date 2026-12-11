module

public import Silmaril.Calculi.Forsp.Spec
public import Silmaril.Calculi.Forsp.Examples
import Silmaril.Proofs.Calculi.Forsp.Execution
import Silmaril.Proofs.Calculi.Forsp.Prefixes

public section
namespace Silmaril.Calculi.Forsp.Proofs

open Reference (rules handler start Value env)
open Examples

/-- The call produces the same configuration except for one saved frame.
All allocation happens in the finite prefix. -/
theorem omegaDiverges : Diverges rules (graph handler) (start omega) := by
  let body := (Reference.label (Obj.list (pop "x" ++ push "x" ++ [.sym "x"])) 2).1
  let a := rules.alloc (start omega).store.world
  let v : Value := .closure body env a.1
  let entry := Config.start body env [v] a.2
  let caller := fun x : String => [((Obj.nil : Value), (x, v) :: env)]
  have pre : Runs rules (graph handler) 9 (start omega) (.more (entry.save (caller "w"))) :=
    moreIff.mpr rfl
  have loop : Runs rules (graph handler) 8 entry (.more (entry.save (caller "x"))) :=
    moreIff.mpr rfl
  exact divergesAfter pre (divergesSave (divergesLoop (by decide) loop) (caller "w"))

/-- Inspect the last live configuration, so that the cost certificate
cannot count unused fuel. -/
private def beforeReturn : ListResult String Int64 Reference.Prim Reference.World → Option Int64
  | .more ⟨.code .nil, ⟨_, [], ⟨_, [.data n], _⟩⟩, []⟩ => some n
  | _ => none

private theorem ofBeforeReturn {body : Value} {n : Nat} {x : Int64}
    (h : beforeReturn (Reference.run n body) = some x) :
    ∃ st, Runs rules (graph handler) (n + 1) (start body) (.done st) ∧
      st.stack = [] ∧ st.world.output = [.data x] := by
  unfold beforeReturn at h
  split at h
  · next e input y fresh he =>
    cases Option.some.inj h
    exact ⟨_, append (moreIff.mpr he) (.done .done), rfl, rfl⟩
  · contradiction

set_option maxRecDepth 16384 in
theorem factorialFive :
    ∃ st, Runs rules (graph handler) 607 (start (factorial 5)) (.done st) ∧
      st.stack = [] ∧ st.world.output = [.data 120] :=
  ofBeforeReturn (n := 606) (by decide +kernel)

end Silmaril.Calculi.Forsp.Proofs

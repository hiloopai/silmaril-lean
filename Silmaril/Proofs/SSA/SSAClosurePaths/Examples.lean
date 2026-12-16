module

public import Silmaril.SSA.SSAClosurePaths.Examples.Defs

/-! Concrete witnesses for the global paths and their pending instructions. -/

public section

namespace SSA.Closure.Paths.Examples.Proofs

private def call (e : Bool) : Call schema (runtime e).ground := .enter .here () ()
private def g (e b : Bool) := Source.machine (runtime e) (spin b) ()

private theorem init (e b : Bool) : g e b none = .tick (.done (.inr (some (call e)))) := by
  rfl'

private theorem active (e : Bool) :
    g e true (some (call e)) =
      .tick (.ask ⟨false, ()⟩ fun _ => .ask ⟨true, ()⟩ fun _ =>
        .tick (.tick (.done (.inr (some (call e)))))) := by
  rfl'

private theorem silent (e : Bool) :
    g e false (some (call e)) = .tick (.tick (.tick (.done (.inr (some (call e)))))) := by
  rfl'

private theorem init_step (e b : Bool) : (g e b).Step none [none] (some (call e)) := by
  rw [Machine.Step, init]
  exact .tick (.done _)

theorem ordered_run :
    (Registers.machine (runtime true) (spin true).ordinary).Path (Registers.start (runtime true) _ ()) ordered := by
  apply ((spin true).ordinary_path_iff _ _ _).mpr
  let t := Stream'.cycle period (by simp [period])
  refine ⟨(fun | 0 => none | _+1 => some (call true)), (fun | 0 => ordered | _+1 => t), rfl, rfl, ?_⟩
  rintro (_ | n)
  · exact ⟨_, init_step _ _, rfl⟩
  refine ⟨[none, some (first true), some second, none, none], ?_, Stream'.cycle_eq period _⟩
  change (g true true (some (call true))).Exec _ _
  rw [active]
  exact .tick (.ask (first true).2 (.ask second.2 (.tick (.tick (.done _)))))

theorem silent_run :
    (Registers.machine (runtime false) (spin false).ordinary).Path (Registers.start (runtime false) _ ())
      (Stream'.const none) := by
  apply ((spin false).ordinary_path_iff _ _ _).mpr
  refine ⟨(fun | 0 => none | _+1 => some (call false)), (fun _ => Stream'.const none), rfl, rfl, ?_⟩
  rintro (_ | n)
  · refine ⟨_, init_step _ _, ?_⟩
    simp only [Stream'.cons_append_stream, Stream'.nil_append_stream, ← Stream'.const_eq]
  refine ⟨[none, none, none], ?_, ?_⟩
  · change (g false false (some (call false))).Exec _ _
    rw [silent]
    exact .tick (.tick (.tick (.done _)))
  · simp only [Stream'.cons_append_stream, Stream'.nil_append_stream, ← Stream'.const_eq]

theorem pending (e : Bool) :
    (Registers.machine (runtime e) (spin true).ordinary).Reaches (Registers.start (runtime e) _ ())
      (beforeSecond e) (.ask ⟨true, ()⟩) := by
  apply ((spin true).ordinary_query_iff _ _ _ _).mpr
  change (g e true).Visit (g e true none) _ _
  rw [init]
  apply Machine.Visit.tick
  apply Machine.Visit.transfer
  rw [active]
  exact .tick (.answer (first e).2 (.query _ _))

theorem blocked :
    ¬ (Registers.machine (runtime false) (spin true).ordinary).Forever (Registers.start (runtime false) _ ()) := by
  rw [Program.ordinary_infinite_iff, ← Source.forever_iff]
  rintro ⟨p, h0, h⟩
  obtain ⟨u, hu⟩ := h 0
  change (g false true (p 0)).Exec _ _ at hu
  rw [h0, init] at hu
  obtain ⟨v, hv⟩ := h 1
  change (g false true (p 1)).Exec _ _ at hv
  cases hu with
  | tick hz =>
    have eq : p 1 = some (call false) := by
      generalize p 1 = y at hz ⊢
      cases hz
      rfl
    rw [eq, active] at hv
    cases hv with
    | tick h =>
      cases h with
      | ask _ h =>
        cases h with
        | ask y _ => rcases y.property with h | h <;> cases h

end SSA.Closure.Paths.Examples.Proofs

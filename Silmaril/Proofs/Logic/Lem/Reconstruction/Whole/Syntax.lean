module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Syntax

public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole.Proofs
open Elaboration
variable {t : Surface.Target} {s u : Scope} {ds : List Surface.Decl} {js : List Job}

private theorem route {d} (a : Action t s d.val u js) (cursor : s.remaining = d :: ds) :
    Route t s d js ∧ u.remaining = ds := by
  obtain ⟨span, d⟩ := d
  have next : u.remaining = s.remaining.tail := by cases a <;> rfl
  refine ⟨?_, by rw [next, cursor]; rfl⟩
  cases a with
  | install _ on ok _ _ _ here =>
    simp only [cursor, List.head?_cons, Option.map_some, Option.getD_some] at here
    cases here
    exact .install on ok
  | scopedSpec | spec => exact .spec
  | inactive off | inactiveClaim off => exact .inactive off
  | modules => exact .modules
  | «alias» => exact .alias
  | value on rhs => exact .definition on rhs
  | claim on => exact .claim on

theorem block (h : Layout t s ds u js) (cursor : s.remaining = ds) : Nonempty (Block t s ds u js) := by
  induction h with
  | done a b c => exact ⟨.done (.done a b c)⟩
  | step a _ ih =>
    obtain ⟨origin, next⟩ := route a cursor
    obtain ⟨rest⟩ := ih next
    exact ⟨.step _ a origin rest⟩
  | nest fresh _ _ ib ih =>
    obtain ⟨child⟩ := ib rfl
    obtain ⟨rest⟩ := ih (congrArg List.tail cursor)
    exact ⟨.nest _ _ fresh child rest⟩

theorem layout (b : Block t s ds u js) : Layout t s ds u js := by
  induction b with
  | done h => exact h
  | step _ a _ _ ih => exact .step a ih
  | nest _ _ h _ _ child ih => exact .nest h child ih

theorem erase (b : Block t s ds u js) : b.erase = ds := by
  induction b <;> simp_all only [Block.erase]

theorem jobs (b : Block t s ds u js) : b.schedule.map Prod.snd = js := by
  induction b <;> simp_all [Block.schedule, List.map_map, Function.comp_def]

private theorem atomic {d} (h : Route t s d js) :
    selectedOperands t (d :: ds) = (js.flatMap fun _ => operands d.val) ++ selectedOperands t ds := by
  cases h with
  | inactive off =>
    obtain ⟨l, d⟩ := d
    cases d <;> first | cases off | simp [selectedOperands, off]
  | install on ok =>
    obtain ⟨l, d⟩ := d
    cases d <;> first | (solve | cases ok) | simp [selectedOperands, on]
  | spec | modules | «alias» => simp [selectedOperands, operands]
  | definition on => simp [selectedOperands, active, Directives.valueSelected, on]
  | claim on => simp [selectedOperands, active, on]

theorem sites (b : Block t s ds u js) :
    b.schedule.flatMap (fun row => operands row.1.val) = selectedOperands t ds := by
  induction b with
  | done => simp [Block.schedule, selectedOperands]
  | step d _ h _ ih => simp [Block.schedule, List.flatMap_map, atomic h, ih]
  | nest _ _ _ _ _ ib ih => simp [Block.schedule, selectedOperands, ib, ih]

private theorem singleton {d j} (r : Route t s d js) (h : j ∈ js) : Route t s d [j] := by
  cases r <;> simp only [List.not_mem_nil, List.mem_singleton] at h
  all_goals subst j; constructor <;> assumption

theorem routed (b : Block t s ds u js) {d j} (h : (d, j) ∈ b.schedule) :
    ∃ sc, Route t sc d [j] := by
  induction b with
  | done => cases h
  | step _ _ rt _ ih =>
    rcases List.mem_append.mp h with hd | tail
    · obtain ⟨j, hj, e⟩ := List.mem_map.mp hd
      cases e
      exact ⟨_, singleton rt hj⟩
    · exact ih tail
  | nest _ _ _ _ _ ib ih => exact (List.mem_append.mp h).elim ib ih

theorem position (b : Block t s ds u js) (i : Fin js.length) :
    ∃ d sc, b.schedule[i.val]? = some (d, js.get i) ∧ Route t sc d [js.get i] := by
  have h := congrArg (fun l : List Job => l[i.val]?) (jobs b)
  rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt] at h
  obtain ⟨⟨d, j⟩, atIdx, eq⟩ := Option.map_eq_some_iff.mp h
  change j = js.get i at eq
  subst j
  obtain ⟨sc, rt⟩ := routed b (List.mem_of_getElem? atIdx)
  exact ⟨d, sc, atIdx, rt⟩

end Silmaril.Logic.Lem.Reconstruction.Whole.Proofs

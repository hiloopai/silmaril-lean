module

public import Silmaril.Machine.MemInterface.V2.Sail.RA.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RA.Proofs

open V2.X86 Silmaril.X86.MemoryModel.Tso

variable {T Q : Type} [DecidableEq T] {P : Control.Program x86Interface T Q}

theorem factors (P : Control.Program x86Interface T Q) :
    Control.Factors (P.run handler noEnv) P.schedule (Control.memory Step noEnv) := by
  rintro ⟨q, s⟩ z ⟨q', s'⟩
  cases z with
  | silent => rfl
  | env => rfl
  | effect t e =>
    constructor
    · rintro ⟨c, r, issue, obs, step⟩
      exact ⟨⟨c, r, issue, obs⟩, by cases obs <;> rfl, step⟩
    · rintro ⟨⟨c, r, issue, obs⟩, _, step⟩
      exact ⟨c, r, issue, obs, step⟩

private theorem project {s s' : State T} {zs : List (Control.Tick T (XEvent T))}
    (h : (Control.memory Step noEnv).MTr s zs s') :
    Execution Step s (Visible.events zs) s' := by
  induction h with
  | refl => exact .nil _
  | @stepL s z u zs v hz _ ih =>
    cases z with
    | silent => exact hz ▸ ih
    | effect => exact .cons hz.2 ih
    | env => exact hz.elim

-- A schedule may include environment placeholders. RA needs no such ticks.
private theorem combine {q q' : Q} {s s' : State T} {zs : List (Control.Tick T (XEvent T))}
    (h : P.schedule.MTr q zs q') (hm : Execution Step s (Visible.events zs) s') :
    Visible.Runs (P.run handler noEnv) (q, s) (Visible.events zs) (q', s') := by
  induction h generalizing s with
  | refl => cases hm; exact ⟨[], .refl, rfl⟩
  | @stepL q z p zs q' hz _ ih =>
    cases z with
    | env =>
      change q = p at hz
      subst q
      exact ih hm
    | silent t =>
      obtain ⟨ws, path, word⟩ := ih hm
      have tick : (P.run handler noEnv).Tr (q, s) (.silent t) (p, s) := ⟨hz, rfl⟩
      exact ⟨.silent t :: ws, .stepL tick path, word⟩
    | effect t e =>
      obtain ⟨c, r, issue, obs⟩ := hz
      cases hm with
      | cons step tail =>
        obtain ⟨ws, path, word⟩ := ih tail
        exact ⟨.effect t e :: ws, .stepL ⟨c, r, issue, obs, step⟩ path,
          congrArg (List.cons e) word⟩

/-- Factor a visible run with both RA states fixed. -/
theorem visible_iff (P : Control.Program x86Interface T Q) (q q' : Q)
    (s s' : State T) (es : List (XEvent T)) :
    Visible.Runs (P.run handler noEnv) (q, s) es (q', s') ↔
      Visible.Runs P.schedule q es q' ∧ Execution Step s es s' := by
  constructor
  · rintro ⟨zs, path, rfl⟩
    obtain ⟨hc, hm⟩ := ((factors P).finite ..).mp path
    exact ⟨⟨zs, hc, rfl⟩, project hm⟩
  · rintro ⟨⟨zs, path, rfl⟩, hm⟩
    exact combine path hm

/-- Characterize the common observation by an independent control and memory execution. -/
theorem runs_iff (P : Control.Program x86Interface T Q) (q q' : Q)
    (m : Mem) (es : List (XEvent T)) (u : Mem) :
    Runs P q q' m es u ↔ Visible.Runs P.schedule q es q' ∧
      ∃ s, Execution Step (initial m) es s ∧ finalMem s = u := by
  constructor
  · rintro ⟨s, h, eq⟩
    obtain ⟨hc, hm⟩ := (visible_iff ..).mp h
    exact ⟨hc, s, hm, eq⟩
  · rintro ⟨hc, s, hm, eq⟩
    exact ⟨s, (visible_iff ..).mpr ⟨hc, hm⟩, eq⟩

end Silmaril.Machine.MemInterface.V2.Sail.RA.Proofs

module

public import Silmaril.Servers.Redis.Game.Defs
public import Silmaril.Games.LTS.Thms
public import Silmaril.Servers.Redis.Institution.Thms
public import Silmaril.Servers.Redis.Thms
import Mathlib.Data.List.Induction

public section

namespace Silmaril.Proofs.Servers.Redis.Game

open Silmaril.Servers Silmaril.Servers.Redis
open Silmaril.Servers.Redis.Game
open Silmaril.Games

private def position : Config → Pos Games.Sig.empty questions
  | .ready _ => .idle
  | .pending _ req => .run req

private theorem run_path {initial : Store} {x y : (lts initial).State} {play : List Move}
    (h : (lts initial).Run x play y) : Path (position x) play (position y) := by
  induction h with
  | nil => exact .nil _
  | tau ht => cases ht
  | vis ht _ ih =>
    cases ht with
    | ask => exact .cons (.ask _) ih
    | answer => exact .cons (.ret _ _) ih

private theorem accepts {x : Config} {o : Move} {p : Pos Games.Sig.empty questions}
    (h : Step (position x) o p) (ho : o.IsO) : ∃ y, Transition x (some o) y := by
  cases x with
  | ready store => cases h with | ask req => exact ⟨_, .ask store req⟩
  | pending store req =>
    cases h with
    | call _ m => exact nomatch m
    | ret => simp [Silmaril.Games.Move.IsO] at ho

theorem lts_denotes_strategy (initial : Store) : (lts initial).Denotes (strategy initial) := by
  intro play
  constructor
  · rintro ⟨final, h⟩
    exact Strategy.mem_ofLTS_of_mem_traces ⟨final, h⟩ ⟨_, run_path h⟩
  · rintro ⟨legal, source, hsource, hprefix⟩
    have sourceTrace : source ∈ (lts initial).Traces := by
      rcases hsource with rfl | ⟨h, _⟩
      · exact ⟨_, .nil _⟩
      · exact h
    rcases hprefix with h | ⟨pre, o, rfl, h, ho⟩
    · exact LTS.traces_of_prefix sourceTrace h
    · obtain ⟨state, hrun⟩ := LTS.traces_of_prefix sourceTrace h
      obtain ⟨_, hpath⟩ := legal
      obtain ⟨_, hpre, hmove⟩ := Path.concat_iff.mp hpath
      rw [← (run_path hrun).det hpre] at hmove
      obtain ⟨next, hnext⟩ := accepts hmove ho
      exact ⟨next, hrun.append (.vis hnext (.nil _))⟩

private theorem run_logPlay (origin initial : Store) (schedule : List (Nat × Command)) :
    (lts origin).Run (.ready initial) (logPlay (run initial schedule).1)
      (.ready (run initial schedule).2) := by
  induction schedule generalizing initial with
  | nil => exact .nil _
  | cons request rest ih =>
    obtain ⟨id, cmd⟩ := request
    have tail := ih (step initial cmd).2
    exact .vis (Transition.ask initial (id, cmd)) (.vis (Transition.answer initial (id, cmd)) tail)

private theorem run_nil {initial : Store} {x y : (lts initial).State}
    (h : (lts initial).Run x [] y) : x = y := by
  cases h with
  | nil => rfl
  | tau ht => cases ht

private theorem run_cons {initial : Store} {x y : (lts initial).State} {o : Move} {tail : List Move}
    (h : (lts initial).Run x (o :: tail) y) :
    ∃ mid, Transition x (some o) mid ∧ (lts initial).Run mid tail y := by
  obtain ⟨first, mid, hnil, hstep, htail⟩ := LTS.Run.cons_inv h
  have he := run_nil hnil
  subst first
  exact ⟨mid, hstep, htail⟩

private theorem completed_run_sound {origin initial final : Store} {play : List Move}
    (h : (lts origin).Run (.ready initial) play (.ready final)) :
    ∃ schedule, play = logPlay (run initial schedule).1 ∧ (run initial schedule).2 = final := by
  induction play using List.twoStepInduction generalizing initial with
  | nil =>
    have he : Config.ready initial = .ready final := run_nil h
    cases he
    exact ⟨[], rfl, rfl⟩
  | singleton first =>
    obtain ⟨_, hstep, htail⟩ := run_cons h
    cases hstep with
    | ask =>
      have he := run_nil htail
      cases he
  | cons_cons first second tail ih =>
    obtain ⟨_, hstep, htail⟩ := run_cons h
    cases hstep with
    | ask _ req =>
      obtain ⟨_, hstep, htail⟩ := run_cons htail
      cases hstep with
      | answer =>
        obtain ⟨schedule, he, hfinal⟩ := ih htail
        obtain ⟨id, cmd⟩ := req
        rw [he]
        exact ⟨(id, cmd) :: schedule, rfl, hfinal⟩

theorem completed_run_iff {initial final : Store} {play : List Move} :
    (lts initial).Run (.ready initial) play (.ready final) ↔
      ∃ schedule, play = logPlay (run initial schedule).1 ∧ (run initial schedule).2 = final := by
  refine ⟨completed_run_sound, ?_⟩
  rintro ⟨schedule, hplay, hfinal⟩
  rw [hplay, ← hfinal]
  exact run_logPlay initial initial schedule

theorem toTrace_logPlay (log : List (State.Op Command Reply)) :
    toTrace (logPlay log) = logTrace log := by
  induction log with
  | nil => rfl
  | cons op rest ih => simp [toTrace, logPlay, logTrace, Trace.seq, List.map_flatMap] at ih ⊢; exact ih

theorem run_play_model (initial : Store) (schedule : List (Nat × Command))
    (unique : (schedule.map Prod.fst).Nodup) :
    (model initial).Tr (toTrace (logPlay (run initial schedule).1)) := by
  have hocc := run_occurrences initial schedule
  have hids : (run initial schedule).1.map State.Op.id = schedule.map Prod.fst := by
    simpa only [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) hocc
  rw [toTrace_logPlay, model_logTrace_iff _ _ (hids.symm ▸ unique)]
  exact ⟨(run initial schedule).2, by rw [hocc]⟩

theorem concurrent_play {initial : Store} {history : History} {outcome : Observation}
    (h : concurrent initial history outcome) :
    (lts initial).Run (.ready initial) (logPlay outcome.1) (.ready outcome.2) ∧
      (model initial).Tr (toTrace (logPlay outcome.1)) := by
  obtain ⟨order, ⟨valid, perm, _⟩, rfl⟩ := h
  refine ⟨run_logPlay initial initial _, run_play_model initial _ ?_⟩
  simpa only [History.schedule, List.map_map, Function.comp_def] using
    (perm.map Invocation.id).nodup_iff.mpr valid.1

end Silmaril.Proofs.Servers.Redis.Game

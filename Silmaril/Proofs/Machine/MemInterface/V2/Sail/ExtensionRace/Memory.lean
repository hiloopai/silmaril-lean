module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Memory.Defs
import Silmaril.Machine.MemInterface.V2.Sail.Extension.Thms
import Silmaril.Machine.MemInterface.V2.Sail.RA.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionRace.FirstFault

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Proofs

open Control V2.X86 Silmaril.X86.MemoryModel.Tso
open RaceUB (Action Policy)
open Cslib (LTS)

variable {A : Interface.{0, 0}} {T Q F : Type} {M : Profile A T F}
    {P : Program x86Interface T Q} {q q' : Q} {m u : Mem}
    {es : List (XEvent T)} {ws : List (XEvent T ⊕ F)}

private theorem issue_left {t c r} :
    (P.map (Extension.inl x86Interface A)).issue q t (.inl c) r q' ↔ P.issue q t c r q' := by
  constructor
  · rintro ⟨d, eq, hi⟩
    have : c = d := Sum.inl.inj eq
    subst d
    exact hi
  · exact fun h => ⟨c, rfl, h⟩

private theorem ungate {P' : Program (Extension.sum x86Interface A) T Q}
    {x y zs} (h : (run M P').MTr x zs y) :
    (P'.run M.model.handle M.model.base.env).MTr x zs y := by
  induction h with
  | refl => exact .refl
  | stepL hz _ ih => exact .stepL hz.1 ih

variable [DecidableEq T] {b : RaceLadder.Model} {sync : Edges T F} {p : Policy}

private theorem project_prefix (maps : MemoryMaps M b) {s}
    (h : Visible.Runs (run M (P.map (Extension.inl x86Interface A)))
      (q, M.initial m) ws (q', s)) :
    ∃ xs, Visible.Runs (P.run (core b).handle (core b).env)
      (q, start b m) xs (q', maps.proj.fn s) ∧ xs.map Sum.inl = ws := by
  obtain ⟨zs, path, eq⟩ := h
  obtain ⟨xs, path', eq'⟩ := (Extension.memory_image M.model P ..).mp ⟨zs, ungate path, eq⟩
  rw [← maps.proj_start m]
  exact ⟨xs, Extension.Model.Hom.visible maps.proj P path', eq'⟩

private theorem lift_prefix (maps : MemoryMaps M b) {s}
    (h : Visible.Runs (P.run (core b).handle (core b).env) (q, start b m) es (q', s)) :
    Visible.Runs (run M (P.map (Extension.inl x86Interface A)))
      (q, M.initial m) (es.map Sum.inl) (q', maps.lift.fn s) := by
  have lift {x y zs} (path : (P.run (core b).handle (core b).env).MTr x zs y) :
      (run M (P.map (Extension.inl x86Interface A))).MTr
        (x.1, maps.lift.fn x.2) (zs.map (Extension.embedTick F)) (y.1, maps.lift.fn y.2) := by
    induction path with
    | refl => exact .refl
    | @stepL x z v zs y hz _ ih =>
      refine .stepL ⟨(Extension.memory_step ..).mpr (Extension.Model.Hom.step maps.lift P hz),
        ?_⟩ ih
      cases z with
      | silent t => exact maps.ready t _
      | effect _ _ | env => trivial
  obtain ⟨zs, path, eq⟩ := h
  rw [← maps.lift_start m]
  exact ⟨_, lift path, by rw [Extension.events_embed, eq]⟩

private theorem core_runs : RaceLadder.Runs b P q q' m es u ↔
    ∃ v, Visible.Runs (P.run (core b).handle (core b).env) (q, start b m) es (q', v) ∧
      finish b v u := by
  cases b with
  | sc | tso => simp [RaceLadder.Runs, core, start, finish]
  | ra => rfl

private theorem memory_runs (maps : MemoryMaps M b) :
    Runs M (P.map (Extension.inl x86Interface A)) q q' m (es.map Sum.inl) u ↔
      RaceLadder.Runs b P q q' m es u := by
  rw [core_runs]
  constructor
  · rintro ⟨s, path, done⟩
    obtain ⟨xs, run', eq⟩ := project_prefix maps path
    have : xs = es := Sum.inl_injective.list_map eq
    subst xs
    exact ⟨_, run', maps.proj_finish s u done⟩
  · rintro ⟨v, path, done⟩
    exact ⟨_, lift_prefix maps path, maps.lift_finish v u done⟩

private def Offer (b : RaceLadder.Model) (p : Policy)
    (P : Program x86Interface T Q) (q : Q) (m : Mem) : Prop :=
  ∃ pre a s t c r e d, Visible.Runs (P.run (core b).handle (core b).env)
    (q, start b m) pre (a, s) ∧ P.issue a t c r d ∧ Observes t c r e ∧
    RaceUB.clean p [] (pre.map Action.mem) = true ∧
    RaceUB.detects p ((pre.map Action.mem).foldl RaceUB.record []) (.mem e) = true

private theorem offer_iff (step : (core (T := T) b).State → XEvent T → (core b).State → Prop)
    (factor : ∀ a xs v, Visible.Runs (P.run (core b).handle (core b).env)
        (q, start b m) xs (a, v) ↔
      Visible.Runs P.schedule q xs a ∧ Execution step (start b m) xs v) :
    Offer b p P q m ↔ RaceUB.Fault P.schedule Action.mem p step q (start b m) := by
  constructor
  · rintro ⟨pre, a, s, t, c, r, e, d, path, issue, obs, ok, hit⟩
    obtain ⟨⟨zs, ctrl, eq⟩, exec⟩ := (factor ..).mp path
    have last : P.schedule.Tr a (.effect t e) d := ⟨c, r, issue, obs⟩
    refine ⟨pre, e, d, s, ⟨zs ++ [.effect t e], LTS.MTr.stepR _ ctrl last, ?_⟩,
      exec, ok, hit⟩
    rw [← eq]
    clear ctrl eq
    induction zs with
    | nil => rfl
    | cons z zs ih => cases z <;> simp [Visible.events, ih]
  · rintro ⟨pre, e, _, s, ctrl, exec, ok, hit⟩
    obtain ⟨a, t, d, path, c, r, issue, obs⟩ := take_offer ctrl
    exact ⟨pre, a, s, t, c, r, e, d, (factor ..).mpr ⟨path, exec⟩, issue, obs, ok, hit⟩

private theorem core_fault : Offer b p P q m ↔ RaceLadder.Fault b p P q m := by
  cases b with
  | sc => exact offer_iff (b := .sc) SCStep (fun a xs v => Visible.sc_iff P q a m v xs)
  | tso => exact offer_iff (b := .tso) XWeakStep (fun a xs v =>
      Visible.tso_execution_iff P q a (xembed m) v xs (.inr fun _ => rfl))
  | ra => exact offer_iff (b := .ra) RA.Step (fun a xs v => RA.visible_iff P q a (RA.initial m) v xs)

theorem memory_fault (maps : MemoryMaps M b) :
    Fault M sync p (P.map (Extension.inl x86Interface A)) q m ↔ RaceLadder.Fault b p P q m := by
  rw [← core_fault]
  constructor
  · rintro ⟨ws, a, s, t, c, r, e, d, path, _, issue, obs, ok, hit⟩
    obtain ⟨xs, run', rfl⟩ := project_prefix maps path
    rw [actions_left] at ok hit
    exact ⟨xs, a, _, t, c, r, e, d, run', issue_left.mp issue, obs, ok, hit⟩
  · rintro ⟨xs, a, v, t, c, r, e, d, path, issue, obs, ok, hit⟩
    refine ⟨xs.map Sum.inl, a, _, t, c, r, e, d, lift_prefix maps path, maps.ready t v,
      issue_left.mpr issue, obs, ?_, ?_⟩
    · rwa [actions_left]
    · rwa [actions_left]

theorem memory_checked (maps : MemoryMaps M b) :
    Checked M sync p (P.map (Extension.inl x86Interface A)) q q' m (es.map Sum.inl) u ↔
      RaceLadder.Checked b p P q q' m es u := by
  rw [Checked, RaceLadder.Checked, memory_fault maps, actions_left, memory_runs maps]

omit [DecidableEq T] in
private theorem actions_erase (ws : List (XEvent T ⊕ F)) :
    actions (fun _ => none) ws = (Extension.expand (fun _ => []) ws).map Action.mem := by
  induction ws with
  | nil => rfl
  | cons e ws ih =>
    cases e with
    | inl e => exact congrArg (Action.mem e :: ·) ih
    | inr _ => exact ih

theorem erase_checked (maps : MemoryMaps M b)
    (api : ∀ {t c r f s v}, M.model.extra t c r f s v →
      Relation.ReflTransGen (core b).env (maps.proj.fn s) (maps.proj.fn v))
    {C : Program (Extension.sum x86Interface A) T Q} {ws : List (XEvent T ⊕ F)}
    (h : Checked M (fun _ => none) p C q q' m ws u) :
    RaceLadder.Checked b p (Extension.hide C) q q' m (Extension.expand (fun _ => []) ws) u := by
  have project {xs a s} (path : Visible.Runs (run M C) (q, M.initial m) xs (a, s)) :
      Visible.Runs ((Extension.hide C).run (core b).handle (core b).env)
        (q, start b m) (Extension.expand (fun _ => []) xs) (a, maps.proj.fn s) := by
    obtain ⟨zs, exec, eq⟩ := path
    rw [← maps.proj_start m]
    exact Extension.erase_visible M.model C maps.proj api ⟨zs, ungate exec, eq⟩
  rcases h with ⟨pre, a, s, t, c, r, e, d, path, _, issue, obs, ok, hit⟩ | ⟨ok, s, path, done⟩
  · rw [actions_erase] at ok hit
    exact .inl (core_fault.mp ⟨_, a, _, t, c, r, e, d, project path, issue, obs, ok, hit⟩)
  · rw [actions_erase] at ok
    exact .inr ⟨ok, core_runs.mpr ⟨_, project path, maps.proj_finish s u done⟩⟩

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Proofs

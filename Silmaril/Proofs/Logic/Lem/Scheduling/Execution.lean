module

public import Silmaril.Logic.Lem.Scheduling.Execution.Defs

public section

namespace Silmaril.Logic.Lem.Elaboration.Scheduling.Execution.Proofs

variable {t : Surface.Target} {reg : Registry} {w v : World} {hooks : Hooks w.rules w.types}
  {f : Surface.File} {fs : List Surface.File} {n : Nat}

theorem file {ready} {a : TypedFile t reg w f v}
    (ok : elaborateFileWith t reg w hooks f ready = .ok ⟨v, a⟩) :
    compileWith (fileBudget f) w hooks a.jobs = .ok ⟨v, a.code⟩ := by
  unfold elaborateFileWith at ok
  split at ok
  · cases ok
  rename_i name hn
  split at ok
  · cases ok
  dsimp only at ok
  cases hh : traceLayout hooks.plan t (origin f) (fileBudget f) (fileScope reg w f name) f.decls with
  | error => rw [hh] at ok; cases ok
  | ok result =>
    obtain ⟨⟨⟨s, j⟩, p⟩, sites, trace⟩ := result
    rw [hh] at ok
    simp only [Except.bind] at ok
    cases he : compileWith (fileBudget f) w hooks j with
    | error => rw [he] at ok; cases ok
    | ok result =>
      obtain ⟨world, code⟩ := result
      rw [he] at ok
      simp only [bind, Except.bind] at ok
      cases hc : NameRestriction.inspect (nameRules reg f j) (fileBudget f) hooks code trace with
      | error => rw [hc] at ok; cases ok
      | ok _ => rw [hc] at ok; cases ok; exact he

private theorem chain {b : Build t reg w fs} (ok : buildChain t reg w hooks n fs = .ok b) :
    b.files.Executed hooks := by
  induction n generalizing reg w fs with
  | zero => cases fs <;> cases ok; trivial
  | succ n ih =>
    cases fs with
    | nil => cases ok; trivial
    | cons f fs =>
      rw [buildChain] at ok
      cases ep : pick reg (f :: fs) with
      | none => rw [ep] at ok; cases ok
      | some p =>
        simp only [ep] at ok
        cases ea : elaborateFileWith t reg w hooks p.file p.ready with
        | error => rw [ea] at ok; cases ok
        | ok z =>
          obtain ⟨v, a⟩ := z
          simp only [ea, bind, Except.bind] at ok
          cases eb : buildChain t a.register v (hooks.forward a.code.extension) n p.rest with
          | error => rw [eb] at ok; cases ok
          | ok more => rw [eb] at ok; cases ok; exact ⟨file ea, ih eb⟩

theorem build {b : Build t reg w fs} (ok : buildWith t reg w hooks n fs = .ok b) :
    b.files.Executed hooks := by
  unfold buildWith at ok
  cases he : buildChain t reg w hooks n fs with
  | error => rw [he] at ok; cases ok
  | ok a =>
    simp only [he, bind, Except.bind] at ok
    split at ok <;> cases ok
    exact chain he

theorem link {r D} {h : Hooks (some r) D} {b : DevelopmentWith r D fs}
    (ok : linkFilesWith r D h fs = .ok b) : b.files.Executed h := by
  unfold linkFilesWith linkAfter at ok
  split at ok
  · cases ok
  by_cases ht : (r.target matches .hol | .isabelle | .ocaml | .coq | .lem) = true
  · erw [ite_eq_left ht] at ok
    change ((validateAgainst [] fs).bind fun _ =>
      (buildWith r.target [] (World.start r D) h fs.length fs).bind fun x => .ok x) = .ok b at ok
    cases hv : validateAgainst [] fs
    · rw [hv] at ok; cases ok
    · cases hb : buildWith r.target [] (World.start r D) h fs.length fs with
      | error => rw [hv, hb] at ok; cases ok
      | ok more => rw [hv, hb] at ok; cases ok; exact build hb
  · erw [ite_eq_right ht] at ok; cases ok

theorem install_tail {fuel s d p jobs} {i : CheckedInstallation w s d p} {provided}
    {rest : Code i.world jobs v}
    (h : compileWith fuel w hooks (.install s d p :: jobs) = .ok ⟨v, .install i provided rest⟩) :
    compileWith fuel i.world (hooks.forward i.extension) jobs = .ok ⟨v, rest⟩ := by
  rw [compileWith] at h
  dsimp only at h
  split at h
  next r hr =>
    cases r with
    | error => cases h
    | ok x =>
      simp only [bind, Except.bind] at h
      split at h
      · cases eq : compileWith fuel x.world (hooks.forward x.extension) jobs with
        | error => rw [eq] at h; cases h
        | ok z =>
          obtain ⟨v', code⟩ := z
          rw [eq] at h
          cases h
          exact eq
      · split at h
        · cases h
        · split at h <;> cases h
  next => cases h

theorem sources {r D h ss} {d : SourceDevelopmentWith r D ss}
    (ok : linkSourcesWith r D h ss = .ok d) : linkFilesWith r D h d.inputs = .ok d.development := by
  unfold linkSourcesWith at ok
  split at ok
  · cases ok
  rename_i fs _
  cases e : linkFilesWith r D h fs with
  | error => rw [e] at ok; cases ok
  | ok b => rw [e] at ok; cases Except.ok.inj ok; exact e

end Silmaril.Logic.Lem.Elaboration.Scheduling.Execution.Proofs

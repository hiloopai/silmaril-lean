module

public import Silmaril.Proofs.Logic.Lem.Directives.Linker.Output.Read

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Output.Proofs
open Elaboration

variable {t : Surface.Target} {js : List Job} {h : History} {k : Key} {text : String}

private theorem job_of_message {fs} (rs : Records t fs js h) (inH : (⟨.function, k⟩, .message text) ∈ h) :
    ∃ s l ts path pub, selected t ts ∧ Address s.visible .function path k ∧
      Job.install s ⟨l, .directive (.compileMessage ts path text)⟩ pub ∈ js := by
  induction rs with
  | base => simp [defaults] at inH
  | skip _ _ ih =>
    obtain ⟨s, l, ts, path, pub, on, addr, mem⟩ := ih inH
    exact ⟨s, l, ts, path, pub, on, addr,.tail _ mem⟩
  | directive on m _ _ ih =>
    rcases List.mem_cons.mp inH with here | tail
    · cases here
      cases m with | message addr => exact ⟨_, _, _, _, _, on, addr, .head _⟩
    · obtain ⟨s, l, ts, path, pub, enabled, addr, mem⟩ := ih tail
      exact ⟨s, l, ts, path, pub, enabled, addr,.tail _ mem⟩

theorem warning_origin {reg w fs used} (b : Build t reg w fs) (rs : Records t fs b.files.jobs.reverse h)
    (hit : (k, text) ∈ warnings h used) :
    ∃ s : Scope, ∃ ts path, InSources fs s.path (.directive (.compileMessage ts path text)) ∧
      selected t ts ∧ Address s.visible .function path k := by
  obtain ⟨_, _, _, hist, _⟩ := warning_iff.mp hit
  obtain ⟨s, _, ts, path, _, on, addr, job⟩ := job_of_message (k := k) (text := text) rs (by rw [hist]; simp)
  exact ⟨s, ts, path, (b.install_origin (List.mem_reverse.mp job)).1, on, addr⟩

private theorem settings_of_job {s l d pub}
    {fs} (rs : Records t fs js h) (mem : Job.install s ⟨l, .directive d⟩ pub ∈ js)
    (use : relevant t (.install s ⟨l, .directive d⟩ pub)) :
    ∃ sym op, Metadata s d sym op ∧ (sym, op) ∈ h := by
  induction rs with
  | base => simp at mem
  | skip no _ ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · rw [← eq, use] at no
      cases no
    · exact ih tail
  | directive _ m _ _ ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
      exact ⟨_, _, m, .head _⟩
    · obtain ⟨sym, op, m', hit⟩ := ih tail
      exact ⟨sym, op, m',.tail _ hit⟩

theorem recorded {reg w fs d kind op owner} (b : Build t reg w fs) (rs : Records t fs b.files.jobs.reverse h)
    (src : InSources fs owner (.directive d)) (on : installs t d) (admin : operation d = some (kind, op)) :
    ∃ s k, s.path = owner ∧ Metadata s d ⟨kind, k⟩ op ∧ (⟨kind, k⟩, op) ∈ h := by
  have enabled : active t (.directive d) := by
    cases d <;> simp [operation] at admin
    all_goals try exact on
    case asciiRep ts _ _ _ => cases ts <;> first | rfl | exact on
  obtain ⟨s, l, p, path, _, mem⟩ := b.adaptedJob src enabled rfl
  have use : relevant t (.install s ⟨l, .directive d⟩ p) := by
    cases d <;> simp [operation] at admin <;> simp [relevant, on]
  obtain ⟨⟨knd, k⟩,a, m, hit⟩ := settings_of_job rs (List.mem_reverse.mpr mem) use
  cases m.operation.symm.trans admin
  exact ⟨s, k, path, m, hit⟩

end Silmaril.Logic.Lem.Directives.Linker.Output.Proofs

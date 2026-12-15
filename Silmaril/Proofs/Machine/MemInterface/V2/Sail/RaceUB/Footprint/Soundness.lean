module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Footprint.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Footprint.Proofs

open Silmaril.X86.MemoryModel.Tso V2.X86
open While (Thread next Move)

variable {A : XEvent Thread → Prop}

private def Ready (A : XEvent Thread → Prop) (path issuer : Thread) :
    Move x86Interface Code → Prop
  | .blocked => True
  | .silent p => Within A path p
  | .request c k => ∀ r e, Control.Observes issuer c r e → A e ∧ Within A path (k r)

private theorem wrap {m : Move x86Interface Code} {f : Code → Code} {p q t : Thread}
    (hm : Ready A p t m) (hf : ∀ x, Within A p x → Within A q (f x)) :
    Ready A q t (m.wrap f) := by
  cases m with
  | blocked => trivial
  | silent => exact hf _ hm
  | request => exact fun r e h => ⟨(hm r e h).1, hf _ (hm r e h).2⟩

private theorem ready (p : Code) (path t : Thread) (h : Within A path p) :
    Ready A path (path ++ t) (next p t) := by
  induction p generalizing path t with
  | skip => trivial
  | atom a =>
    cases a with
    | ret v => cases v <;> cases t <;> trivial
    | request c k =>
      cases t with
      | cons => trivial
      | nil => rw [List.append_nil]; exact h
  | ite b p q _ _ =>
    cases b with
    | ret v =>
      cases v with
      | none => trivial
      | some b =>
        cases t with
        | cons => trivial
        | nil => cases b <;> first | exact h.2.1 | exact h.2.2
    | request c k =>
      cases t with
      | cons => trivial
      | nil =>
        rw [List.append_nil]
        intro r e obs
        obtain ⟨ok, rest⟩ := h.1 r e obs
        exact ⟨ok, rest, h.2⟩
  | seq p q ih _ =>
    simp only [next]
    split
    · cases t with
      | cons => trivial
      | nil => exact h.2
    · exact wrap (ih path t h.1) (fun _ hx => ⟨hx, h.2⟩)
  | whileDo b p _ =>
    cases t with
    | cons => trivial
    | nil => exact ⟨h.1, ⟨h.2, h⟩, trivial⟩
  | par p q ihp ihq =>
    cases t with
    | nil => simp only [next]; split <;> trivial
    | cons b ts =>
      rw [show path ++ b :: ts = (path ++ [b]) ++ ts by simp]
      cases b
      · exact wrap (ihp _ ts h.1) (fun _ hx => ⟨hx, h.2⟩)
      · exact wrap (ihq _ ts h.2) (fun _ hx => ⟨h.1, hx⟩)

theorem visible {p q : Code} {es : List (XEvent Thread)} (h : Within A [] p)
    (run : Visible.Runs (While.program x86Interface).schedule p es q) :
    ∀ e ∈ es, A e := by
  obtain ⟨zs, path, rfl⟩ := run
  induction zs generalizing p with
  | nil => simp [Visible.events]
  | cons z zs ih =>
    obtain ⟨w, step, rest⟩ := Cslib.LTS.MTr.cons_iff.mp path
    cases z with
    | env =>
      change p = w at step
      subst w
      exact ih h rest
    | silent t =>
      have hh := ready p [] t h
      change next p t = .silent w at step
      rw [step] at hh
      exact ih hh rest
    | effect t e =>
      obtain ⟨c, r, ⟨k, eq, rfl⟩, obs⟩ := step
      have hh := ready p [] t h
      rw [eq] at hh
      obtain ⟨ok, more⟩ := hh r e obs
      intro f mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ok
      · exact ih more rest f mem

theorem no_fault {p : Code} {policy : Policy} {S : Type}
    (step : S → XEvent Thread → S → Prop) (s : S) (h : Within A [] p)
    (owners : ∀ e f, A e → A f → conflicts policy e f = true → e.thread = f.thread) :
    ¬ Fault (While.program x86Interface).schedule Action.mem policy step p s := by
  rintro ⟨pre, f, q, _, sched, _, _, fault⟩
  obtain ⟨xs, e, ys, split, hit, unordered⟩ := (detects_iff ..).mp fault
  have mem : Action.mem e ∈ pre.map Action.mem := by rw [split]; simp
  obtain ⟨e', he', eq⟩ := List.mem_map.mp mem
  cases eq
  have all := visible h sched
  exact unordered (hb_same_thread ys (owners e f (all e (List.mem_append_left _ he'))
    (all f (by simp)) hit))

end Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Footprint.Proofs

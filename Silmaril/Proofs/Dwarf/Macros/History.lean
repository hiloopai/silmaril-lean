module

public import Silmaril.Dwarf.Macros.History
import Silmaril.Proofs.Dwarf.Macros.Grammar
import Silmaril.Proofs.Dwarf.Macros.Files
import Silmaril.Proofs.Dwarf.Macros.Objects
import Silmaril.Proofs.Dwarf.Macros.Operands
import Silmaril.Proofs.Dwarf.Macros.Directives

public section
namespace Silmaril.Proofs.Dwarf.Macros
open Silmaril.Dwarf Silmaril.Dwarf.Macros

variable {c : Context} {h : Line.History} {obs : Line.Inputs} {image : Line.Image}
  {eff : Effect} {k : Nat} {evs : List Resolved}

private theorem target_sound {us : List Records} {off : Nat} {sup : Bool}
    (ok : target us off sup = .ok eff) :
    ∃ u, us.filter (·.start == off) = [u] ∧ eff = .inr (u.located sup) := by
  unfold target at ok
  split at ok
  · exact ⟨_, by assumption, (Except.ok.inj ok).symm⟩
  · contradiction

private theorem interpret_sound (w : Line.Witnessed h image c.home.source.cu.header.id obs)
    {i : Located} (ok : interpret c obs i = .ok eff) : Yields c h obs.invocation i eff := by
  obtain ⟨owner,t,r⟩ := i
  cases r <;> simp only [interpret, bind_ok] at ok
  case define =>
    obtain ⟨_, hz, eq⟩ := ok
    cases Except.ok.inj eq
    exact .define (text_sound hz)
  case undefine =>
    obtain ⟨_, hz, eq⟩ := ok
    cases Except.ok.inj eq
    exact .undefine (text_sound hz)
  case leave =>
    cases Except.ok.inj ok
    exact .leave
  case extension => contradiction
  case enter =>
    cases owner
    · simp only [Bool.false_eq_true, ↓reduceIte] at ok
      split at ok
      · subst t
        obtain ⟨id, hid, eq⟩ := (bind_ok ..).mp ok
        cases Except.ok.inj eq
        exact .enter (fileId_sound w ((require_ok ..).mp hid))
      · contradiction
    · contradiction
  case includeUnit sup off =>
    split at ok
    · rename_i both
      obtain ⟨rfl, rfl⟩ := both
      obtain ⟨u, hu, rfl⟩ := target_sound ok
      exact .localUnit hu
    · split at ok
      · rename_i allowed
        obtain ⟨p, hp, hu⟩ := (bind_ok ..).mp ok
        obtain ⟨u, sel, rfl⟩ := target_sound hu
        exact .peerUnit ((require_ok ..).mp hp) allowed.2 allowed.1 sel
      · contradiction

private theorem separate (as bs : List Located) {inv : Line.Invocation}
    (der : Derives c h inv (as ++ bs) evs) :
    ∃ x y, Derives c h inv as x ∧ Derives c h inv bs y ∧ evs = x ++ y := by
  induction as generalizing evs with
  | nil => exact ⟨[], _, .nil, der, rfl⟩
  | cons i rest ih =>
    cases der with
    | emit he tail =>
      obtain ⟨x, y, hx, hy, rfl⟩ := ih tail
      exact ⟨_, y, .emit he hx, hy, rfl⟩
    | imported hu head tail =>
      obtain ⟨x, y, hx, hy, rfl⟩ := ih tail
      exact ⟨_, y, .imported hu head hx, hy, (List.append_assoc ..).symm⟩

private theorem walk_sound (w : Line.Witnessed h image c.home.source.cu.header.id obs)
    {ops : List Located} {acc : List Resolved} (ok : walk c obs k ops acc = .ok evs) :
    ∃ xs, Derives c h obs.invocation ops xs ∧ evs = acc.reverse ++ xs := by
  induction k generalizing ops acc with
  | zero =>
    cases ops <;> simp [walk] at ok
    exact ⟨[], .nil, by simp [ok]⟩
  | succ k ih =>
    cases ops with
    | nil => exact ⟨[], .nil, by simpa [walk] using ok.symm⟩
    | cons i rest =>
      simp only [walk, bind_ok] at ok
      obtain ⟨effect, hi, more⟩ := ok
      have yields := interpret_sound w hi
      cases effect with
      | inl ev =>
        obtain ⟨xs, hx, he⟩ := ih more
        exact ⟨_, .emit yields hx, by simpa using he⟩
      | inr body =>
        obtain ⟨xs, hx, he⟩ := ih more
        obtain ⟨x, y, h1, h2, rfl⟩ := separate body rest hx
        exact ⟨_, .imported yields h1 h2, he⟩

theorem history_sound (w : Line.Witnessed h image c.home.source.cu.header.id obs)
    (ok : history c obs k = .ok evs) :
    Derives c h obs.invocation (c.home.macros.root.located false) evs := by
  obtain ⟨_, hx, rfl⟩ := walk_sound w ok
  exact hx

variable {start : Nat} {split : Bool} {other : Option Line.Image}

theorem openObjects_sound (ok : openObjects image start split other = .ok c) :
    FromObjects image start split other c := by
  simp only [openObjects, bind_ok] at ok
  obtain ⟨home, homeOk, ok⟩ := ok
  cases other with
  | none =>
    cases Except.ok.inj ok
    exact ⟨load_sound homeOk, rfl, by simp⟩
  | some obj =>
    obtain ⟨peer, matchOk, eq⟩ := (bind_ok ..).mp ok
    cases Except.ok.inj eq
    obtain ⟨same, paired⟩ := pair_sound matchOk
    exact ⟨load_sound homeOk, congrArg some same, by simpa using paired⟩

theorem checkHistory_sound {run : Compilation} {script : List Directives.Action}
    {mode : Directives.Spelling} {s : Directives.State}
    (objects : openObjects image start split other = .ok c)
    (files : Line.Witnessed run.files image c.home.source.cu.header.id obs)
    (actions : run.actions script) (ok : checkHistory c obs k script mode = .ok s) :
    Correct run image start split other c obs.invocation mode script s := by
  cases hp : Line.checkPrimary c.home.source obs <;> simp [checkHistory, hp, bind_ok] at ok
  split at ok
  next primary =>
    obtain ⟨evs, raw, ok⟩ := (bind_ok ..).mp ok
    split at ok
    · contradiction
    · cases Except.ok.inj ok
      exact ⟨openObjects_sound objects, files.emitted, primary_sound files hp,
        fileId_sound files primary, actions, evs, history_sound files raw, (check_iff ..).mp (by assumption)⟩
  next => contradiction

end Silmaril.Proofs.Dwarf.Macros

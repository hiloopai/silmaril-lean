module

public import Silmaril.Calculi.Forth.TypedInstitution.Examples.Defs

public section
namespace Silmaril.Proofs.Calculi.Forth.TypedInstitution.Examples

open Silmaril.Calculi.Forth Silmaril.Calculi.Forth.Typed.Examples
open Silmaril.Calculi.Forth.TypedInstitution Silmaril.Calculi.Forth.TypedInstitution.Examples

private theorem agree (xs : List Cell) (h : Typed.Fits spec [.flag] xs) (r : Outcome Cell) :
    Eval machine ⟨[.prim (), .branch .yes .yes], xs, []⟩ r ↔
      Eval machine ⟨[.lit (.inr 7)], xs, []⟩ r := by
  cases xs with
  | nil => cases h
  | cons a xs =>
    have left : Eval machine ⟨[.prim (), .branch .yes .yes], a :: xs, []⟩ (.ok (.inr 7 :: a :: xs)) := by
      apply run_sound (n := 7)
      rcases a with (_ | _) | n <;> rfl
    have right : Eval machine ⟨[.lit (.inr 7)], a :: xs, []⟩ (.ok (.inr 7 :: a :: xs)) :=
      run_sound (n := 2) rfl
    exact ⟨fun e => left.deterministic e ▸ right, fun e => right.deterministic e ▸ left⟩

theorem legal : linked.Sat (Dialect.operational Kind) equation := by
  apply Set.ext
  rintro ⟨xs, r⟩
  exact and_congr_right fun h => agree xs h r

theorem unrestricted : ¬ linked.erase.Sat (Dialect.raw Kind) equation.erase := by
  intro eq
  change {io : List Cell × Outcome Cell | Eval machine ⟨[.prim (), .branch .yes .yes], io.1, []⟩ io.2} =
    {io | Eval machine ⟨[.lit (.inr 7)], io.1, []⟩ io.2} at eq
  have hit : Eval machine ⟨[.prim (), .branch .yes .yes], [], []⟩ (.error .underflow) :=
    run_sound (n := 1) rfl
  have miss : Eval machine ⟨[.lit (.inr 7)], [], []⟩ (.error .underflow) :=
    (Set.ext_iff.mp eq ([], .error .underflow)).mp hit
  have ok : Eval machine ⟨[.lit (.inr 7)], [], []⟩ (.ok [.inr 7]) := run_sound (n := 2) rfl
  cases miss.deterministic ok

theorem recurse_empty : concrete.behavior (Dialect.operational Kind) recurse = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨xs, r⟩ ⟨_, e⟩
  change Eval machine ⟨[.call .loop], xs, []⟩ r at e
  obtain ⟨n, hn⟩ := eval_iff_run.mp e
  nomatch (loop_forever n xs []).symm.trans hn

end Silmaril.Proofs.Calculi.Forth.TypedInstitution.Examples
